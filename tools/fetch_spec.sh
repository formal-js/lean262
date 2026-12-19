#!/usr/bin/env bash
# Downloads the pinned ECMA-262 draft and the Unicode data into spec/, and checks them against
# the committed SHA-256 sums. Files already present and correct are kept.
set -euo pipefail
cd "$(dirname "$0")/../spec"
rev=$(cat REVISION)
tc39=(spec.html table-binary-unicode-properties-of-strings.html
      table-binary-unicode-properties.html table-nonbinary-unicode-properties.html)
ucd=(UnicodeData.txt DerivedCoreProperties.txt DerivedNormalizationProps.txt NormalizationTest.txt
     CaseFolding.txt SpecialCasing.txt PropertyValueAliases.txt PropList.txt Scripts.txt
     ScriptExtensions.txt emoji/emoji-data.txt)
emoji=(emoji-sequences.txt emoji-zwj-sequences.txt)
fetch() { [ -s "$2" ] || { echo "fetching $2"; curl -sfL "$1" -o "$2.part" && mv "$2.part" "$2"; }; }
for f in "${tc39[@]}"; do fetch "https://raw.githubusercontent.com/tc39/ecma262/$rev/$f" "$f"; done
for f in "${ucd[@]}"; do fetch "https://www.unicode.org/Public/18.0.0/ucd/$f" "$(basename "$f")"; done
for f in "${emoji[@]}"; do fetch "https://www.unicode.org/Public/18.0.0/emoji/$f" "$f"; done
shasum -a 256 --quiet -c SHA256SUMS CaseSHA256SUMS NormalizationSHA256SUMS RegExpSHA256SUMS
