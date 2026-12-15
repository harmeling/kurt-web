// renders scripts/og-image.html to og-image.png (2560x1280: 1280x640 at 2x, 100px from every edge), the preview image of links: node scripts/og_image.cjs
const path = require('path');
const { chromium } = require('playwright');
(async () => {
  const browser = await chromium.launch();
  const page = await browser.newPage({ viewport: { width: 1280, height: 640 }, deviceScaleFactor: 2 });
  await page.goto('file://' + path.join(__dirname, 'og-image.html'));
  await page.screenshot({ path: path.join(__dirname, '..', 'og-image.png') });
  await browser.close();
})();
