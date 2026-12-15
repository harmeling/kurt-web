#!/usr/bin/env bash
set -euo pipefail

# the playground from a release of Kurt (its tag: the public repository harmeling/kurt-lang at
# that tag), or from a Kurt checkout (a directory; default ../kurt-lang-dev, where Kurt is developed):
#
#     ./update.sh v0.8.1          # a release -- what the workflow sync.yml does
#     ./update.sh ../kurt-lang-dev  # a checkout, e.g. to try what isn't released yet
#
# REFERENCE_FROM=main: the reference from kurt-lang's branch main, which may be ahead of the release (a
# fix in doc/kurt-ref.md needs no release). REFERENCE_ONLY=1: only the reference, the playground stays.
web_dir=$(cd "$(dirname "$0")" && pwd)
source=${1:-../kurt-lang-dev}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
clone() {   # a branch or tag of the public repository
    git -c advice.detachedHead=false clone -q --depth 1 --branch "$1" https://github.com/harmeling/kurt-lang.git "$2"
}
if [ -n "${REFERENCE_ONLY:-}" ] && [ "${REFERENCE_FROM:-}" = main ]; then
    lang_dir=                   # the playground's Kurt isn't needed
elif [[ "$source" =~ ^v[0-9] ]]; then
    clone "$source" "$tmp/kurt-lang"
    lang_dir="$tmp/kurt-lang"
else
    lang_dir=$source
fi
if [ "${REFERENCE_FROM:-}" = main ]; then
    clone main "$tmp/kurt-lang-main"
    reference_dir="$tmp/kurt-lang-main"
    reference_source="kurt-lang main ($(git -C "$reference_dir" rev-parse --short HEAD))"
else
    reference_dir=$lang_dir
    reference_source=$source
fi

if [ -z "${REFERENCE_ONLY:-}" ]; then
python3 "$lang_dir/scripts/build_standalone.py" -o "$web_dir/kurt.py"
rm -rf "$web_dir/tutorial" "$web_dir/keywords" "$web_dir/proofs" "$web_dir/exercises"
rm -f "$web_dir"/theories/*.kurt
mkdir -p "$web_dir/theories" "$web_dir/tutorial" "$web_dir/keywords" "$web_dir/proofs/mafi1"     # (the layout of Kurt's repository: readable links, `#file=tutorial/02-...`)
cp "$lang_dir"/src/kurt/theories/*.kurt "$web_dir/theories/"
cp "$lang_dir"/tutorial/*.kurt "$web_dir/tutorial/"
cp "$lang_dir"/keywords/*.kurt "$web_dir/keywords/"
cp "$lang_dir"/proofs/mafi1/*.kurt "$web_dir/proofs/mafi1/"     # the course "Mathematik für Informatik 1"
# the proofs the paper shows (proofs/classics, the Gauss sum, the sequences), each folder a menu: a proof that
# loads its lemmas (`load gauss-lemmas`) finds them next to it
for folder in classics natural-numbers analysis; do
    if [ -d "$lang_dir/proofs/$folder" ]; then
        mkdir -p "$web_dir/proofs/$folder"
        cp "$lang_dir/proofs/$folder"/*.kurt "$web_dir/proofs/$folder/"
    fi
done
# the exercises, each topic with its scene in theory/ (loaded as `load theory/NAME`)
if [ -d "$lang_dir/exercises" ]; then
    for topic in "$lang_dir"/exercises/*/; do
        name=$(basename "$topic")
        mkdir -p "$web_dir/exercises/$name/theory"
        cp "$topic"*.kurt "$web_dir/exercises/$name/"
        cp "$topic"theory/*.kurt "$web_dir/exercises/$name/theory/"
    done
fi
fi    # REFERENCE_ONLY
# llms.txt, the overview for AI agents, at the site's root, from where the reference comes (kurt-lang main in
# the daily sync): its links to the repository's files made absolute (to github.io: www.kurt-lang.org forwards
# every path to the start page)
if [ -f "$reference_dir/llms.txt" ]; then
    repo=https://github.com/harmeling/kurt-lang
    sed -e "s#](doc/kurt-ref.md)#](https://harmeling.github.io/kurt-web/reference/)#" \
        -e "s#](\([^):]*\)/)#]($repo/tree/main/\1)#" \
        -e "s#](\([^):]*\))#]($repo/blob/main/\1)#" \
        "$reference_dir/llms.txt" > "$web_dir/llms.txt"
fi
# the reference (doc/kurt-ref.md as a website, MkDocs with the Material theme) in reference/, by that
# Kurt's own script; a Kurt without it (0.10 and older) keeps reference/ as it is. PYTHON: a Python with
# mkdocs-material (e.g. a venv's); SKIP_REFERENCE=1: not built.
python=${PYTHON:-python3}
if [ ! -f "$reference_dir/scripts/build_reference_site.py" ]; then
    echo "The reference: skipped, $reference_source has no scripts/build_reference_site.py"
elif [ -n "${SKIP_REFERENCE:-}" ]; then
    echo "The reference: skipped (SKIP_REFERENCE)"
elif ! "$python" -c 'import mkdocs, material' 2>/dev/null; then
    echo "The reference needs mkdocs-material: pip install mkdocs-material (or PYTHON=..., or SKIP_REFERENCE=1)" >&2
    exit 1
else
    # the dates of the sitemap: the date of the source's last commit, not of the build (a daily
    # build of the same source changes nothing)
    if git -C "$reference_dir" rev-parse -q --verify HEAD >/dev/null 2>&1; then
        export SOURCE_DATE_EPOCH=$(git -C "$reference_dir" log -1 --format=%ct)
    fi
    "$python" "$reference_dir/scripts/build_reference_site.py" --out "$tmp/reference" --strict
    rm -rf "$web_dir/reference"
    mv "$tmp/reference" "$web_dir/reference"
    echo "The reference: from $reference_source"
fi
if [ -z "${REFERENCE_ONLY:-}" ]; then
    python3 "$web_dir/scripts/generate_language.py" "$lang_dir"
fi
python3 "$web_dir/scripts/generate_manifest.py"
python3 "$web_dir/scripts/cache_name.py"       # a new cache name whenever something it caches changed
python3 "$web_dir/scripts/smoke_test.py"
echo "Synchronized from $source (the reference: $reference_source). Review and commit the changes when ready."
