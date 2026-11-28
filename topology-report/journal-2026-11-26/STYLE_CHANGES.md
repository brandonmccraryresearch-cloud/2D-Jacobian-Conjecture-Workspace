# STYLE_CHANGES — journal-style restyle, 2026-11-26

Requested by Brandon (2026-11-26 07:00 CST): bring the papers to a top-tier-journal look, with citation links and colour, using the preamble of the corrected topology report (`main_corrected.tex`, 2026-11-25) as the model.

**This is a styling pass only.** No sentence, number, claim, grade, label or reference target was changed. The body diff against the previous edition is limited to the items listed under "Body edits" below, each of which is markup.

## Common style (all three documents)

- Engine: LuaLaTeX (TeX Live 2026, `jacobian-conjecture-2d` env), 3 passes.
- Fonts (Brandon's rule): Noto Sans text (real Regular/Bold/Italic/BoldItalic) with a per-glyph Fira Sans fallback chain (luaotfload); Noto Sans Mono for code; Noto Sans Math v3.000 (bundled in `fonts/`, has the OpenType MATH table; sha256 `9dda7e17…97ca28`) with a Fira Math range fallback. `\tracinglostchars` on; 0 missing characters.
- Palette: the exact light-mode palette of the topology report (`trueaccent` #1A73E8, `truetext` #174EA6, `opentext` #B05B00, `falsetext` #A50E0E, neutral greys). Blue / orange / red are the report's proved / open / refuted colours; the blue–orange pair is colour-blind-safe, red is only used together with a text label.
- Headings: section numbers in accent blue, hairline rule under section titles (titlesec); part pages with accent rule (combined paper).
- Running header/footer (fancyhdr): short title left, author right, edition line and page number in the footer, hairline rules.
- Captions: small, bold blue label, grey text, ragged right.
- Title block: accent double rule, centred title, date in grey; abstract in a light panel with a blue left rule.
- Theorem-like environments: heading in dark blue bold; remarks in grey italic heading.
- Tables: booktabs rules in light grey, light grey header row shading, slightly opened row spacing.
- Links (hyperref `colorlinks`): cross-references and URLs in accent blue, citations in a second blue. Every bibliography entry that already stated an arXiv identifier, a DOI or a zbMATH/JFM review number now carries a working `\href`. No identifier was invented. Link texts use `\nolinkurl` so long identifiers break at punctuation without a false hyphen.
- Status highlighting, used sparingly and only where the text already states the status: small tinted tags (`\stproved`, `\stopen`, `\strefuted`, `\stneutral`).

## Figures: why the earlier editions looked black and white

The figure files were already in colour (measured: every figure has saturated pixels; the Jacobian status map ~43 % coloured, the IRH phase-band ~11 %). Nothing in the figures was greyscale, and no figure needed regenerating. The monochrome look came from the typography around them: black headings, black captions, links set to `hidelinks` in the IRH draft (no visible link colour at all) and to a dark navy `blue!60!black` in the combined paper, and no colour anywhere in tables or labels. That is what this pass changes.

## Topology report, journal edition (`main_journal.tex`)

- New file beside `main_corrected.tex`; `main_corrected.tex` is untouched (byte-identical to Brandon's upload `Corrected__2__0_gmtg.tex`).
- Pages: 23 (unchanged). 3 passes: 0 errors, 0 undefined, 0 missing characters, 0 overfull boxes.
- Links in the PDF: 265 internal, 32 external annotations (28 distinct). Before: 265 internal, 2 external.
- Preamble changes: math-font path now relative (`./fonts/`), so the source zip is self-contained; `\tracinglostchars=2` switched on (it was only in a comment); section numbers in accent blue; header rule width fixed (`0.3t` typo → `0.4pt`); caption labels blue; title-block rule and abstract panel as in the other two papers; citations in the second blue; bibliography labels coloured.
- Bibliography: 22 identifiers that the entries already stated (arXiv ids, Zenodo DOIs) are now links. Four entries gained a DOI or arXiv link copied from the verified bibliography of the combined paper, where the same work is cited with its identifier: Jelonek 1993 (doi:10.4064/ap-58-3-259-266), Keller 1939 (doi:10.1007/BF01695502), Wright 1997 (doi:10.1215/ijm/1256068982), and the J. Algebra 471 paper of Valqui–Guccione–Guccione (arXiv:1401.1784v3).
- Entries left unlinked because no identifier is stated in either bibliography (none invented; a later pass could look DOIs up in Crossref and add them after checking each one): Abhyankar1977, AbhyankarMoh1975, Alpoge2026, AppelgateOnishi1985, ArtalBartolo1994, BajbarStein2018, BCW1982, BelovKanelKontsevich2007, BialynickiBirulaRosenlicht1962, Borisov2014, Borisov2015, Borisov2020, BraunDiasVenatoSantos2020, BraunDiasVenatoSantos2022, Broughton1988, Campbell2011, CimaGasullManosas1996, CimaEtAl1997, CoboGutierrezLlibre2002, CynkRusek1991, deBondt2015, Domrina2000, Domrina2006, DomrinaOrevkov1998, DuboulozPalka2018, DuboulozPauliOstvaer2019, Egorov2002, Egorov2004, EisenbudNeumann1985, FavreJonsson2004, FavreJonsson2011, AFP2026, GaleNikaido1965, Gordon1972, Gurjar1980, GurjarMiyanishi2008, Gutierrez1995, HaLe1984, Hadamard1906, Heitmann1990, Jelonek1999, Jelonek2002, Kaliman1993, KurdykaRusek1988, Le2008, LeWeber1994, MirandaNeto2019, Moh1983, Nagata1988, Neumann1989, NeumannNorbury2002, NguyenRuas2018, ThuyNguyen2023, ThuyNguyen2025, NguyenValetteValette2013, NguyenVanChau1999, NguyenVanChau2012, Orevkov1987, Orevkov1990, Orevkov1996, Orevkov2001, Palais1959, Palomar2026, Pinchuk1994, Plastock1974, Rabier1997, Ramanujam1971, Rangachev2023, RodriguezDiaz2026, SBS2026, SiersmaTibar1995, Tang2026, vdE2000, Vitushkin1971, Wang1980, Zoladek2008.

## 2026-11-26 — title size
Title size changed from \\Huge to \\huge at Brandon's request (main_journal.tex l.244). No other change; rebuilt clean, 23 pp.
