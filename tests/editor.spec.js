const { test, expect } = require('@playwright/test');

// the editor (index.html): checked while typing, the results in the editor

test.beforeEach(async ({ page }) => {
  await page.goto('/');
  await expect(page.locator('#version')).toHaveText(/^Kurt \d/, { timeout: 60000 });
});

async function typeProof(page, text, timeout = 60000) {
  await page.locator('#editor').fill(text);
  await expect(page.locator('body')).not.toHaveClass(/stale/, { timeout });
  await expect(page.locator('#status')).not.toHaveText(/Checking/);
}

test('checks while typing and shows the reasons at the ends of the lines', async ({ page }) => {
  await typeProof(page, 'load propositional\nprop A, B\nuse A implies B\nuse A\nB\n');
  await expect(page.locator('#status')).toHaveText('Proof checked');
  await expect(page.locator('#editorHighlight .hint', { hasText: '; by 3(4)' })).toBeVisible();
  await expect(page.locator('#problemsSummary')).toContainText('No problems');
});

test('marks an error in its line and the gutter, and lists it', async ({ page }) => {
  await typeProof(page, 'load propositional\nprop A, B, C\nuse A\nC\n');
  await expect(page.locator('#status')).toHaveText(/1 error/);
  await expect(page.locator('#editorHighlight .diag-err')).toHaveText('C');
  await expect(page.locator('#lineNumbers .err-num')).toHaveText('4');
  await page.locator('#problems > summary').click();
  const problem = page.locator('.problem.err');
  await expect(problem).toContainText('line 4');
  await expect(problem).toContainText('can not derive');
  await problem.click();
  await expect(page.locator('#editor')).toBeFocused();
  await expect(page.locator('#lineInfo')).toContainText('4: ProofError');
});

test('reports all errors, and a todo after an error (Kurt 0.8.1)', async ({ page }) => {
  await typeProof(page, 'load propositional\nprop A, B, C\nuse A\nC\nB\ntodo A and C\n');
  await expect(page.locator('#status')).toHaveText('2 errors, 1 todo');
  await expect(page.locator('#lineNumbers .err-num')).toHaveText(['4', '5']);
  await expect(page.locator('#lineNumbers .todo-num')).toHaveText('6');
});

test('shows the details of a line on hover, and marks the lines its step uses', async ({ page }) => {
  await typeProof(page, 'load propositional\nprop A, B\nuse A implies B\nuse A\nB\n');
  const box = await page.locator('#editor').boundingBox();
  const lineHeight = await page.locator('#editor').evaluate(e => parseFloat(getComputedStyle(e).lineHeight));
  await page.mouse.move(box.x + 20, box.y + 12 + 4.5 * lineHeight);
  await expect(page.locator('#tooltip')).toBeVisible();
  await expect(page.locator('#tooltip')).toContainText('premise');
  await expect(page.locator('#lineNumbers .ref-num')).toHaveText(['3', '4']);
  await expect(page.locator('#lineNumbers .self-num')).toHaveText('5');
  await page.locator('#tooltip a[data-line="3"]', { hasText: 'line 3' }).click();   // (the file name links line 3 too, Kurt 0.14)
  await expect(page.locator('#lineInfo')).toContainText('3: use A implies B');
});

test('says what Kurt says about the line of the cursor, also on a phone', async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await typeProof(page, 'load propositional\nprop A, B\nuse A implies B\nuse A\nB\n');
  await page.locator('#editor').evaluate(e => { e.focus(); const at = e.value.indexOf('\nB') + 1; e.setSelectionRange(at, at); });
  await expect(page.locator('#lineInfo')).toContainText('5: B   ; by 3(4)');
  await page.locator('#lineInfo').click();
  await expect(page.locator('#lineInfo')).toContainText('premise');
  // the reasons right after the text, not at a column off the screen
  const hint = await page.locator('#editorHighlight .hint', { hasText: 'by 3(4)' }).boundingBox();
  expect(hint.x + hint.width).toBeLessThan(390);
});

test('keeps the indentation on Enter, and the reasons can be switched off', async ({ page }) => {
  await typeProof(page, 'load propositional\nprop A\nassume A');
  await page.locator('#editor').press('End');
  await page.keyboard.press('Control+End');
  await page.keyboard.press('Enter');
  await page.keyboard.type('    A');
  await page.keyboard.press('Enter');
  await expect(page.locator('#editor')).toHaveValue('load propositional\nprop A\nassume A\n    A\n    ');
  await page.locator('#viewBtn').click();
  await page.locator('#reasonsToggle').uncheck();
  await expect(page.locator('#editorHighlight .hint')).toHaveCount(0);
  await page.locator('#reasonsToggle').check();
});

test('links the repository of Kurt, and the old addresses of the playground still work', async ({ page }) => {
  await expect(page.locator('.header-link[href="https://github.com/harmeling/kurt-lang"]')).toBeVisible();
  await expect(page.locator('.header-link[href="https://arxiv.org/abs/2612.20362"]')).toBeVisible();
  // the version and the fingerprint of kurt.py (the first 12 hex digits of its SHA-256, as Kurt prints it when it starts)
  await expect(page.locator('#version')).toHaveText(/^Kurt \d+\.\d+\.\d+ \([0-9a-f]{12}\)$/, { timeout: 60000 });
  // Report a problem: a new issue of kurt-lang, filled in with the version and a link to the proof
  await expect(page.locator('#reportLink')).toBeVisible();
  const report = await page.evaluate(() => { const link = document.getElementById('reportLink'); link.onclick(); return link.href; });
  expect(report).toContain('https://github.com/harmeling/kurt-lang/issues/new?title=Playground');
  const body = new URL(report).searchParams.get('body');
  expect(body).toContain('What happened, and what did you expect?');
  expect(body).toMatch(/The proof, in the playground: http\S+#(file|proof)=/);
  expect(body).toMatch(/Kurt \d+\.\d+\.\d+, [0-9a-f]{12} \(SHA-256 of kurt\.py\), in the playground/);
  expect(body).toContain('Browser: Mozilla');
  await page.goto('/next.html#proof=dHJ1ZQo');
  await expect(page).toHaveURL(/\/#proof=dHJ1ZQo$/);
  await page.goto('/classic.html#proof=dHJ1ZQo');                   // the classic playground, retired (2026-10-12)
  await expect(page).toHaveURL(/\/#proof=dHJ1ZQo$/);
  await expect(page.locator('#editor')).toHaveValue('true\n', { timeout: 60000 });
});

test('shows the file and line being checked, and checks a loaded theory only once (Kurt 0.8.2)', async ({ page }) => {
  test.setTimeout(300000);   // checking natural.kurt and the theories it loads the first time: over 60 s on a CI runner (Kurt 0.14)
  await page.evaluate(() => {
    window.seen = [];
    new MutationObserver(() => window.seen.push([document.querySelector('#status').textContent,
      document.querySelector('#progress').classList.contains('active')]))
      .observe(document.querySelector('#status'), { childList: true, characterData: true, subtree: true });
  });
  await typeProof(page, 'load natural\nnat n\nn = n\n', 240000);
  let seen = await page.evaluate(() => window.seen);
  const progress = seen.filter(([text, active]) => active && /^Checking \S+\.kurt · line \d+ of \d+ · file \d+ of \d+$/.test(text));
  expect(progress.some(([text]) => text.startsWith('Checking natural.kurt'))).toBe(true);
  await expect(page.locator('#progress')).not.toHaveClass(/active/);
  // a change: the theory isn't checked again
  await page.evaluate(() => { window.seen = []; });
  await typeProof(page, 'load natural\nnat n\nn = n\nn = n\n', 240000);   // (it may wait for the first check)
  seen = await page.evaluate(() => window.seen);
  expect(seen.some(([text]) => text.includes('natural.kurt'))).toBe(false);
});

test('opens an exercise, which loads its scene from theory/, and a solved part counts (Kurt 0.8.3)', async ({ page }) => {
  await page.locator('#examplesContainer .btn', { hasText: 'exercises' }).click();
  await expect(page.locator('.menu-heading', { hasText: 'knights and knaves' })).toBeVisible();
  await page.locator('.dropdown-menu .item', { hasText: '1-truth-and-lies.kurt' }).click();
  await expect(page.locator('#status')).toHaveText('Checked, 4 todos left', { timeout: 60000 });
  // part (a), solved: one todo fewer
  const text = await page.locator('#editor').inputValue();
  const solved = text.replace('proof\n    todo\nqed', 'proof\n    assume (A says S) ∧ knight(A)\n        A says S\n        knight(A)\n        knight(A) ⇔ S\n        S\nqed');
  await typeProof(page, solved);
  await expect(page.locator('#status')).toHaveText('Checked, 3 todos left');
});

test('links a file of the playground by its name, an edited one with its folder, and refuses other files', async ({ page, context }) => {
  await page.locator('#examplesContainer .btn', { hasText: 'exercises' }).click();
  await page.locator('.dropdown-menu .item', { hasText: '1-truth-and-lies.kurt' }).click();
  await expect(page.locator('#status')).toHaveText('Checked, 4 todos left', { timeout: 60000 });
  await page.locator('#fileBtn').click();
  await page.locator('#shareBtn').click();
  await expect(page).toHaveURL(/#file=exercises\/01-knights-and-knaves\/1-truth-and-lies\.kurt$/);
  const exercise = await page.locator('#editor').inputValue();
  // the link opens the file, which finds its scene in theory/
  const other = await context.newPage();
  await other.goto(page.url());
  await expect(other.locator('#status')).toHaveText('Checked, 4 todos left', { timeout: 60000 });
  await expect(other.locator('#editor')).toHaveValue(exercise);
  // edited: the text goes in the link, with the folder of the scene
  const solved = exercise.replace('proof\n    todo\nqed', 'proof\n    assume (A says S) ∧ knight(A)\n        A says S\n        knight(A)\n        knight(A) ⇔ S\n        S\nqed');
  await typeProof(page, solved);
  await page.locator('#fileBtn').click();
  await page.locator('#shareBtn').click();
  await expect(page).toHaveURL(/#proof=[\w-]+&folder=exercises\/01-knights-and-knaves\/$/);
  await other.goto(page.url());
  await expect(other.locator('#status')).toHaveText('Checked, 3 todos left', { timeout: 60000 });
  // only what the manifest lists
  await other.goto('/#file=../kurt.py');
  await expect(other.locator('#status')).toHaveText('The playground has no file ../kurt.py', { timeout: 60000 });
  await other.goto('/#file=tutorial/02-prove-an-implication.kurt');
  await expect(other.locator('#editor')).toHaveValue(/show/, { timeout: 60000 });
});

// ---- the shell and the certificate: a run of the whole proof (from the classic playground, 2026-10-12) ----

test('continues in the shell where the check stopped', async ({ page }) => {
  await typeProof(page, 'load propositional\nprop A, B\nuse A\nuse A implies B\nshow A and B\nproof\n    B\n    A and C\nqed\n');
  await page.locator('#shellBtn').click();
  await expect(page.locator('#shellPrompt')).toHaveText(';[8]', { timeout: 60000 });   // the failing line
  await expect(page.locator('#shellHint')).toContainText('at the failing line');
  await expect(page.locator('#shellHint')).toContainText('A and B');                   // the next step
  await expect(page.locator('#shellInput')).toHaveValue('    ');                       // inside the proof
  await page.locator('#shellInput').pressSequentially('A and B');
  await page.locator('#shellInput').press('Enter');
  await expect(page.locator('#shellOutput')).toContainText('by and-intro(proof.kurt:3, proof.kurt:7)');
  await expect(page.locator('#shellPrompt')).toHaveText(';[9]');
  await page.locator('#shellInput').fill('qed');
  await page.locator('#shellInput').press('Enter');
  await expect(page.locator('#shellOutput')).toContainText('; by 8');
  await page.locator('#shellCopyBtn').click();                                          // before the failing line
  await expect(page.locator('#editor')).toHaveValue(/    B\n    A and B\nqed\n    A and C/);
  await page.locator('#shellCloseBtn').click();
  await expect(page.locator('#shellBar')).toBeHidden();
});

test('continues at a breakpoint, and completes with Tab in the shell', async ({ page }) => {
  test.setTimeout(300000);   // checking number.kurt and the theories it loads the first time: over 60 s on a CI runner (Kurt 0.14)
  await typeProof(page, 'load number\ncalc on\nbreakpoint\n1 + 1 = 2\n', 240000);   // (`load number` with Kurt 0.14.0: over 60 s on a CI runner)
  await page.locator('#shellBtn').click();
  await expect(page.locator('#shellHint')).toContainText('at the breakpoint', { timeout: 60000 });
  await page.locator('#shellInput').fill('17*42=');
  await page.locator('#shellInput').press('Tab');
  await expect(page.locator('#shellInput')).toHaveValue('17*42=714');
});

test('downloads the certificate of a checked proof from the File menu, and none of a rejected one', async ({ page }) => {
  await typeProof(page, 'prop A\nuse A\nA\n');
  await page.locator('#fileBtn').click();
  for (const id of ['#loadBtn', '#saveBtn', '#shareBtn', '#certificateBtn']) await expect(page.locator(id)).toBeVisible();
  const download = page.waitForEvent('download');
  await page.locator('#certificateBtn').click();
  expect((await download).suggestedFilename()).toMatch(/\.kurtc$/);           // named after the file
  await expect(page.locator('#fileMenu')).toBeHidden();
  await typeProof(page, 'prop A, B\nuse A\nB\n');
  await page.locator('#fileBtn').click();
  await page.locator('#certificateBtn').click();
  await expect(page.locator('#status')).toHaveText(/No certificate/, { timeout: 60000 });
});

// ---- the rest of the page (from the classic playground's tests, 2026-10-12) ----------------------------

test('creates a restorable share link and keeps the draft', async ({ page, context }) => {
  await page.locator('#editor').fill('true\n');
  await page.locator('#fileBtn').click();
  await page.locator('#shareBtn').click();
  await expect(page).toHaveURL(/#proof=/);
  const other = await context.newPage();
  await other.goto(page.url());
  await expect(other.locator('#editor')).toHaveValue('true\n');
  await page.reload();
  await expect(page.locator('#editor')).toHaveValue('true\n');
});

test('offers touch symbols and registers its offline worker', async ({ page }) => {
  await page.locator('#editor').fill('');
  await page.locator('#symbolBar .symbol', { hasText: '∀' }).click();
  await expect(page.locator('#editor')).toHaveValue('∀');
  await expect.poll(() => page.evaluate(() => navigator.serviceWorker.getRegistration().then(Boolean))).toBeTruthy();
});

test('scrolls a long menu that does not fit into the window', async ({ page }) => {
  await page.setViewportSize({ width: 900, height: 500 });
  await page.locator('.menu-wrapper button', { hasText: 'keywords' }).click();
  const menu = page.locator('.menu-wrapper', { hasText: 'keywords' }).locator('.dropdown-menu');
  await expect(menu).toBeVisible();
  const box = await menu.boundingBox();
  expect(box.y + box.height).toBeLessThanOrEqual(500);
  expect(await menu.evaluate(m => m.scrollHeight > m.clientHeight)).toBeTruthy();
  const last = menu.locator('.item', { hasText: /\d\d-\w+\.kurt/ }).last();
  await last.scrollIntoViewIfNeeded();
  await last.click();
  await expect(page.locator('#editor')).toHaveValue(/lean/);
});

test('checks a lesson that loads a file next to it', async ({ page }) => {
  await page.locator('.menu-wrapper button', { hasText: 'tutorial' }).click();
  const menu = page.locator('.menu-wrapper', { hasText: 'tutorial' }).locator('.dropdown-menu');
  const lesson = menu.locator('.item', { hasText: '12-write-and-load-a-reusable-theory.kurt' });
  await lesson.scrollIntoViewIfNeeded();
  await lesson.click();
  await expect(page.locator('#editor')).toHaveValue(/load my-theory/);
  await expect(page.locator('#status')).toHaveText('Proof checked', { timeout: 60000 });
});

test('opens and closes the help, which explains the shell and the certificate', async ({ page }) => {
  await page.locator('#helpBtn').click();
  const help = page.locator('#helpDialog');
  await expect(help).toBeVisible();
  await expect(help).toContainText('The shell');
  await expect(help).toContainText('certificate');
  await expect(page.locator('#referenceLink')).toHaveAttribute('href', 'reference/');
  await page.keyboard.press('Escape');
  await expect(help).toBeHidden();
  await page.locator('#helpBtn').click();
  await page.locator('#helpCloseBtn').click();
  await expect(help).toBeHidden();
});

test('changes the text size in the View menu, and keeps the menus inside a phone screen', async ({ page }) => {
  const size = () => page.evaluate(() => getComputedStyle(document.documentElement).getPropertyValue('--code-font-size').trim());
  await page.locator('#viewBtn').click();
  await page.locator('#fontResetBtn').click();
  await expect.poll(size).toBe('15px');
  await page.locator('#fontLargerBtn').click();
  await expect.poll(size).toBe('16px');
  await expect(page.locator('#fontSizeLabel')).toHaveText('16');
  await page.locator('#fontResetBtn').click();
  await page.locator('#viewBtn').click();                             // closes it
  await page.setViewportSize({ width: 390, height: 844 });            // an iPhone
  for (const [button, menu] of [['#viewBtn', '#viewMenu'], ['#fileBtn', '#fileMenu']]) {
    await page.locator(button).click();
    const box = await page.locator(menu).boundingBox();
    expect(box.x).toBeGreaterThanOrEqual(0);
    expect(box.x + box.width).toBeLessThanOrEqual(390);
    await page.locator(button).click();
  }
});

test('switches between the dark and the light theme, and remembers it', async ({ page }) => {
  const theme = () => page.evaluate(() => document.documentElement.dataset.theme);
  const first = await theme();
  await page.locator('#themeBtn').click();
  expect(await theme()).not.toBe(first);
  await page.reload();
  expect(await theme()).not.toBe(first);
  await expect(page.locator('#themeBtn')).toHaveText(first === 'dark' ? 'Dark' : 'Light');
});

test('shows the first lesson of the tutorial on a first visit, checked', async ({ page }) => {
  await expect(page.locator('#editor')).toHaveValue(/01-apply-an-implication-modus-ponens/);
  await expect(page.locator('#status')).toHaveText('Proof checked', { timeout: 60000 });
});

test('a proof of the paper opens by its link and loads its lemmas from its folder', async ({ page }) => {
  test.setTimeout(300000);   // (analysis.kurt and the theories it loads, checked the first time)
  await page.goto('/#file=proofs/natural-numbers/gauss.kurt');
  await expect(page.locator('#editor')).toHaveValue(/load gauss-lemmas/, { timeout: 60000 });
  await expect(page.locator('#status')).toHaveText('Proof checked', { timeout: 240000 });
});

test('lands on the first lesson, not on the file that was open before', async ({ page }) => {
  await page.goto('/#file=tutorial/02-prove-an-implication.kurt');
  await expect(page.locator('#editor')).toHaveValue(/02-prove-an-implication/);
  await page.goto('/');
  await page.reload();
  await expect(page.locator('#editor')).toHaveValue(/01-apply-an-implication-modus-ponens/);
});

test('a label in a hover can not break out of a link', async ({ page }) => {
  const attributes = await page.evaluate(() => {
    const box = document.createElement('div');
    box.innerHTML = markdownToHtml('**rule:** `A` ([line 2](file:///play/proof.kurt#L2) "[x](file:///play/a"onmouseover="alert(1))")');
    return [...box.querySelectorAll('*')].flatMap(element => element.getAttributeNames());
  });
  expect(attributes.filter(name => name.startsWith('on'))).toEqual([]);
});

test('a link names a folder of the manifest only, not a property of an object', async ({ page }) => {
  const folders = await page.evaluate(async () => {
    await getManifest();
    return { constructor: await manifestFiles('constructor'), proto: await manifestFiles('__proto__'), known: await manifestFiles('tutorial/') };
  });
  expect(folders.constructor).toEqual([]);
  expect(folders.proto).toEqual([]);
  expect(folders.known.length).toBeGreaterThan(5);
});

test('has a content security policy, and nothing the page loads breaks it', async ({ page }) => {
  const violations = [];
  page.on('console', message => { if (/Content Security Policy|Refused to/i.test(message.text())) violations.push(message.text()); });
  await page.reload();
  await expect(page.locator('#status')).toHaveText('Proof checked', { timeout: 60000 });
  await page.locator('#themeBtn').click();
  await page.locator('#fileBtn').click();
  expect(await page.locator('meta[http-equiv="Content-Security-Policy"]').count()).toBe(1);
  expect(violations).toEqual([]);
});

test('a line with < or > is shown as written, its comment starts at its own ;', async ({ page }) => {
  const shown = await page.evaluate(() => ['x < 0 ∨ x = 0 ∨ x > 0   ; by trichotomy', '$x * $x >= 0', 'case x <= 0 "a;b <"'].map(line => {
    const box = document.createElement('div'); box.innerHTML = highlightLine(line);
    return { text: box.textContent, comment: [...box.querySelectorAll('.tok-comment')].map(e => e.textContent) };
  }));
  expect(shown.map(s => s.text)).toEqual(['x < 0 ∨ x = 0 ∨ x > 0   ; by trichotomy', '$x * $x >= 0', 'case x <= 0 "a;b <"']);
  expect(shown.map(s => s.comment)).toEqual([['; by trichotomy'], [], []]);
});

test('has the proofs of the course mafi1 in a menu of their own', async ({ page }) => {
  await page.locator('.menu-wrapper button', { hasText: 'mafi1' }).click();
  const menu = page.locator('.menu-wrapper', { hasText: 'mafi1' }).locator('.dropdown-menu');
  const lesson = menu.locator('.item', { hasText: '06-subspaces.kurt' });
  await lesson.scrollIntoViewIfNeeded();
  await lesson.click();
  await expect(page.locator('#editor')).toHaveValue(/load vectorspace/);
  await expect(page.locator('#status')).toHaveText('Proof checked', { timeout: 120000 });
  // a line that nothing later cites is a hint (Kurt 0.9), faded, not a todo
  if (!/^Kurt 0\.8\./.test(await page.locator('#version').textContent())) {
    await expect(page.locator('#problemsSummary')).toContainText('not used');
    await expect(page.locator('#editorHighlight .diag-unused').first()).toBeVisible();
    await expect(page.locator('#lineNumbers .todo-num')).toHaveCount(0);
  }
});

test('resizes the editor and the shell with the bar between them, and puts the shell beside the editor', async ({ page }) => {
  await page.setViewportSize({ width: 1400, height: 900 });
  await typeProof(page, 'prop A\nuse A\nA\n');
  await page.locator('#shellBtn').click();
  await expect(page.locator('#shellPrompt')).toBeVisible({ timeout: 60000 });
  const box = async sel => page.locator(sel).boundingBox();
  const [shell, divider] = [await box('#shellBar'), await box('#shellDivider')];
  expect(shell.y).toBeGreaterThan((await box('.editor-panel')).y);                 // below the editor
  await page.mouse.move(divider.x + divider.width / 2, divider.y + divider.height / 2);
  await page.mouse.down(); await page.mouse.move(divider.x + divider.width / 2, divider.y - 150, { steps: 5 }); await page.mouse.up();
  expect((await box('#shellBar')).height).toBeGreaterThan(shell.height + 100);    // taller
  await page.reload();
  await expect(page.locator('#version')).toHaveText(/^Kurt \d/, { timeout: 60000 });
  await page.locator('#shellBtn').click();
  await expect(page.locator('#shellPrompt')).toBeVisible({ timeout: 60000 });
  expect((await box('#shellBar')).height).toBeGreaterThan(shell.height + 100);    // remembered
  await page.locator('#viewBtn').click();
  await page.locator('#shellSideToggle').check();
  const [editor, beside] = [await box('.editor-panel'), await box('#shellBar')];
  expect(beside.x).toBeGreaterThan(editor.x + editor.width - 1);                  // to the right
  expect(Math.abs(beside.y - editor.y)).toBeLessThan(2);
});

// ---- the details of every line, links to other files, the edits of each file kept (2026-10-15) ----

test('shows the details of a declaration and of a parse, links a rule of a theory, and Back returns', async ({ page }) => {
  await typeProof(page, 'load propositional\nprop A, B\nparse (A and B)\nuse A\nuse B\nA and B\n');
  await expect(page.locator('#status')).toHaveText('Proof checked');
  const box = await page.locator('#editor').boundingBox();
  const lineHeight = await page.locator('#editor').evaluate(e => parseFloat(getComputedStyle(e).lineHeight));
  const hover = async line => {
    // away first (the tooltip of the line before may cover this line), then over the line
    await page.mouse.move(box.x - 40, box.y - 40); await expect(page.locator('#tooltip')).toBeHidden();
    await page.mouse.move(box.x + 20, box.y + 12 + (line - 0.5) * lineHeight); await expect(page.locator('#tooltip')).toBeVisible();
  };
  if (!/^Kurt 0\.8\./.test(await page.locator('#version').textContent())) {      // (Kurt 0.9 or newer says what a line without a reason does)
    await hover(2);
    await expect(page.locator('#tooltip')).toContainText('statements');        // `prop A, B`: as in VS Code
    await hover(3);
    await expect(page.locator('#tooltip')).toContainText('sexpr');             // what `parse` printed
  }
  await hover(6);
  const rule = page.locator('#tooltip a[href^="#file=theories/propositional.kurt&line="]');
  await expect(rule).toHaveText(/propositional\.kurt:\d+/);
  await rule.click();
  await expect(page).toHaveURL(/#file=theories\/propositional\.kurt&line=\d+$/);
  await expect(page.locator('#editor')).toHaveValue(/and-intro/, { timeout: 60000 });
  await page.goBack();
  await expect(page.locator('#editor')).toHaveValue(/parse \(A and B\)/, { timeout: 60000 });
});

test('keeps the edits of each file, names the file in the address bar, and discards the edits on request', async ({ page }) => {
  await page.locator('#examplesContainer .btn', { hasText: 'exercises' }).click();
  await page.locator('.dropdown-menu .item', { hasText: '1-truth-and-lies.kurt' }).click();
  await expect(page).toHaveURL(/#file=exercises\/01-knights-and-knaves\/1-truth-and-lies\.kurt$/);
  await expect(page.locator('#status')).toHaveText('Checked, 4 todos left', { timeout: 60000 });
  const exercise = await page.locator('#editor').inputValue();
  const solved = exercise.replace('proof\n    todo\nqed', 'proof\n    assume (A says S) ∧ knight(A)\n        A says S\n        knight(A)\n        knight(A) ⇔ S\n        S\nqed');
  await typeProof(page, solved);
  await expect(page.locator('#status')).toHaveText('Checked, 3 todos left');
  // another file, and back: the edited version
  await page.locator('#examplesContainer .btn', { hasText: 'exercises' }).click();
  await page.locator('.dropdown-menu .item', { hasText: '2-two-islanders.kurt' }).click();
  await expect(page).toHaveURL(/2-two-islanders\.kurt$/);
  await expect(page.locator('#editor')).not.toHaveValue(solved);
  await page.goBack();
  await expect(page).toHaveURL(/1-truth-and-lies\.kurt$/);
  await expect(page.locator('#editor')).toHaveValue(solved);
  await expect(page.locator('#status')).toHaveText('Checked, 3 todos left', { timeout: 60000 });
  await page.reload();
  await expect(page.locator('#editor')).toHaveValue(solved, { timeout: 60000 });
  // the file as it came, on request
  await page.locator('#fileBtn').click();
  await expect(page.locator('#revertBtn')).toBeVisible();
  await page.locator('#revertBtn').click();
  await expect(page.locator('#editor')).toHaveValue(exercise);
  await expect(page.locator('#status')).toHaveText('Checked, 4 todos left', { timeout: 60000 });
  await page.locator('#fileBtn').click();
  await expect(page.locator('#revertBtn')).toBeHidden();
});

test('a file that a proof loads is used as edited here, like an unsaved file in an editor', async ({ page }) => {
  await page.goto('/#file=exercises/01-knights-and-knaves/theory/island.kurt');
  await expect(page.locator('#editor')).toHaveValue(/knight/, { timeout: 60000 });
  await typeProof(page, (await page.locator('#editor').inputValue()) + '\nprop Zzz\nZzz\n');
  await expect(page.locator('#status')).toHaveText(/1 error/);
  await page.goto('/#file=exercises/01-knights-and-knaves/1-truth-and-lies.kurt');
  await expect(page.locator('#status')).toHaveText(/1 error/, { timeout: 60000 });          // (the scene, as edited)
  await page.goto('/#file=exercises/01-knights-and-knaves/theory/island.kurt');
  await page.locator('#fileBtn').click();
  await page.locator('#revertBtn').click();
  await page.goto('/#file=exercises/01-knights-and-knaves/1-truth-and-lies.kurt');
  await expect(page.locator('#status')).toHaveText('Checked, 4 todos left', { timeout: 60000 });
});

test('the editor takes the window down to the footer, also in a narrow window', async ({ page }) => {
  await page.setViewportSize({ width: 900, height: 900 });
  const panel = await page.locator('.editor-panel').boundingBox(), footer = await page.locator('.app-footer').boundingBox();
  expect(footer.y + footer.height).toBeLessThanOrEqual(901);
  expect(panel.y + panel.height).toBeGreaterThan(footer.y - 40);
});

test('the reference next to the playground: its pages, the links between them, Kurt highlighted', async ({ page, request }) => {
  const start = await request.get('/reference/');
  test.skip(start.status() === 404, 'no reference/ (a Kurt without scripts/build_reference_site.py)');
  await page.goto('/reference/building-the-grammar/');
  await expect(page.locator('h1')).toContainText('Building the grammar');
  await expect(page.locator('#sec-4-6')).toBeVisible();
  await expect(page.locator('.highlight .kd', { hasText: 'chain' }).first()).toBeVisible();   // a Kurt block
  await page.locator('article a[href="../terms-symbols-and-their-roles/#sec-3-1"]').first().click();
  await expect(page).toHaveURL(/terms-symbols-and-their-roles\/#sec-3-1$/);
  await expect(page.locator('#sec-3-1')).toBeVisible();
});

// a proof whose last line takes more than 8 s of search (Kurt's tests/test_budgets.py, `twice_case(10)`: a false goal
// after a disjunction with one alternative twice; the decoy case of an earlier Kurt is fast since 0.11)
function slowProof(n = 10) {
  const alts = Array.from({ length: n - 1 }, (_, i) => `A${i}`);
  const lines = ['load propositional', `prop ${[...alts, 'G'].join(', ')}`, `use ${[...alts, alts[alts.length - 1]].join(' or ')}`];
  for (const a of alts.slice(0, -1)) lines.push(`use ${a} implies G`);
  lines.push('G');
  return lines.join('\n') + '\n';
}

test('Cancel stops a long check at its next step and keeps the worker (cross-origin isolated)', async ({ page }) => {
  // server.py sends the headers of cross-origin isolation (on GitHub Pages: the service worker), so the page
  // has a SharedArrayBuffer: Cancel sets a flag that Kurt reads at its next step, the worker stays
  expect(await page.evaluate(() => self.crossOriginIsolated)).toBe(true);
  await page.evaluate(() => { window.firstWorker = worker; });
  await page.locator('#editor').fill(slowProof());
  await expect(page.locator('#cancelBtn')).toBeVisible({ timeout: 30000 });
  const started = Date.now();
  await page.locator('#cancelBtn').click();
  await expect(page.locator('#status')).toHaveText(/^Cancelled/, { timeout: 10000 });
  expect(Date.now() - started).toBeLessThan(2500);                       // (stopped by the flag, not killed after 3 s)
  expect(await page.evaluate(() => worker === window.firstWorker)).toBe(true);
  await expect(page.locator('#cancelBtn')).toBeHidden();
  // the same worker checks the next proof
  await typeProof(page, 'load propositional\nprop A, B\nuse A implies B\nuse A\nB\n');
  await expect(page.locator('#status')).toHaveText('Proof checked');
  expect(await page.evaluate(() => worker === window.firstWorker)).toBe(true);
});

test('Cancel kills the worker where there is no SharedArrayBuffer', async ({ page }) => {
  // (a page that isn't cross-origin isolated: GitHub Pages at the first visit, before the service worker)
  await page.evaluate(() => { window.firstWorker = worker; cancelFlag = null; });
  await page.locator('#editor').fill(slowProof());
  await expect(page.locator('#cancelBtn')).toBeVisible({ timeout: 30000 });
  await page.locator('#cancelBtn').click();
  await expect(page.locator('#status')).toHaveText(/Loading Kurt runtime|^Cancelled/);
  expect(await page.evaluate(() => worker === window.firstWorker)).toBe(false);
  await expect(page.locator('#version')).toHaveText(/^Kurt \d/, { timeout: 60000 });
});
