# CORRECTIONS — main_corrected.tex (2026-11-25)

Corrections applied to the text of Brandon's topology report against the claim-by-claim audit in [REPORT.md](REPORT.md) (incl. "Addendum: leftover citations"). Base text: `main.tex` (= `main_original.tex` + compile/layout fixes FIX-1..FIX-10, all kept). No claim raised above its audited grade; no claim added beyond REPORT.md. Item (f), the Alpöge counterexample, is correct as written and unchanged. Unchecked items (e.g. the Kanel-Belov–Fedorov body claim, van den Essen 2026, Weyr 1886) are left as the report states them.

Line numbers refer to `main.tex`. Applied by `_apply_corrections.py` (each old string matched exactly once).

## CORR-1 — Section "Architecture 4" paragraph on Rodríguez Díaz (main.tex l.1102)

**Old:**

```latex
proved that if $\overline{A}$ is a \textbf{primary $\overline{A}$-submodule of $B$}
```

**New:**

```latex
argued that if $\overline{A}$ is a \textbf{primary $\overline{A}$-submodule of $B$}
```

**Audit reason:** Audit P1: the reduction is graded C (E24 gap 1, ramification index, still open), so "proved" is too strong for this step.

## CORR-2 — Same paragraph (main.tex l.1102)

**Old:**

```latex
A direct weighted-grading argument on total degree then eliminates this remaining index-3 ring, proving every 2D étale extension with primary integral closure is integral \cite{RodriguezDiaz2024}.
```

**New:**

```latex
Under the primary hypothesis the problem therefore reduces to the single index-3 ring $\mathbb{C}[y, xy, x^2 y, x^3 y - c x]$ with $c \neq 0$, which is Wright's simplest unresolved case. The preprint's final step (Theorem 3.12), which seeks to eliminate this ring by a weighted-grading argument, has a gap: it changes linear coordinates and then reuses the normal form of Proposition 3.10, a statement in the structural coordinates of Wright's Theorem 3.1, which are fixed only up to $y \mapsto \lambda y + h(x)$. For example, the coordinate change $(x, y + 5x)$, which has Jacobian 1 and preserves the fibration, carries the ring to one containing $y + 5x$, which is regular in both variables. This is a gap in the proof, not a counterexample; the conditional reduction survives, but the conditional integrality claim does not follow from the argument as written (arXiv lists only v1 and v2) \cite{RodriguezDiaz2024}.
```

**Audit reason:** Audit P1: Thm 3.12 elimination step invalid (B/I1, SymPy 1.14.0 + Singular 4.4.1, plant caught); counter-model (x, y+5x). Only v1 and v2 exist.

## CORR-3 — Figure 5 comparative matrix, Wright/integral-closure row (main.tex l.1140)

**Old:**

```latex
$\mathrm{JC}_2$ proved in preprint when $\overline{A} \subset B$ is a primary submodule (eliminating $m = 3, \alpha_1 = 0$)
```

**New:**

```latex
preprint reduces $\mathrm{JC}_2$, when $\overline{A} \subset B$ is a primary submodule, to the index-3 ring $m = 3, \alpha_1 = 0$ (its elimination step has a gap)
```

**Audit reason:** Audit P1 table: report l.99 "eliminating m=3, alpha_1=0" WRONG (B/I1).

## CORR-4 — Section "Hybrid directions", item "Extend Wright's De Rham Residue Obstruction" (main.tex l.1178)

**Old:**

```latex
collapses the primary (single-valuation) case to a single Danilov--Gizatullin surface of index 3 \cite{RodriguezDiaz2024}.
```

**New:**

```latex
collapses the primary (single-valuation) case to a single Danilov--Gizatullin surface of index 3, whose elimination remains open because the preprint's final step has a gap \cite{RodriguezDiaz2024}.
```

**Audit reason:** Consistency with CORR-2 (audit P1).

## CORR-5 — Section "Architecture 5", Theorem R sentence (main.tex l.1108)

**Old:**

```latex
is equivalent to full $\mathrm{JC}_2$, with only depth $\le 1$ (neither $L_\infty$ nor first blow-ups are dicritical) and a restricted free-point $E_2$ bridge (pole order $\le 1$) currently proved.
```

**New:**

```latex
is equivalent to full $\mathrm{JC}_2$ and remains open. In the same unrefereed programme (the author working with AI research agents), the dicritical depth is shown to be $\ge 2$ and every candidate dicritical $E_S$ is shown to have depth $\ge 4$ (both at grade B in the author's HLRE grading), and the slot case $a_0 = -1$ is closed by a theorem checked in the Lean kernel; none of this proves Theorem R.
```

**Audit reason:** Audit P2: "only depth <=1 ... currently proved" is STALE. Record: L7 depth >=2 at B; W2-SLOT gives every E_S depth >=4 (B/I1); corollary_N1_unconditional kernel theorem for a_0=-1; Theorem R open (CAMPAIGN_PLAN §24).

## CORR-6 — Section 5 "Epistemic Calibration" paragraph (main.tex l.920)

**Old:**

```latex
Unrefereed 2026 formal-verification work (McCrary et al., Lean 4 and Singular)
```

**New:**

```latex
Unrefereed 2026 formal-verification work (B.\ D.\ McCrary with AI research agents, Lean 4 and Singular)
```

**Audit reason:** Audit P2: correct in substance; "et al." means AI agents.

## CORR-7 — Bibliography, McCrary2026

**Old:**

```latex
\bibitem{McCrary2026} B.\ D.\ McCrary et al.,
```

**New:**

```latex
\bibitem{McCrary2026} B.\ D.\ McCrary (with AI research agents),
```

**Audit reason:** Audit P2: co-workers are AI agents. DOI 10.5281/zenodo.23023490 is the branch-(a,b) Lean record (memory 2026-10-20), kept.

## CORR-8 — Section "Architecture 1", Borisov three-dessin paragraph (main.tex l.912)

**Old:**

```latex
produces a hypothetical Keller map of degree pair \textbf{$(108, 72)$}, the \emph{exact} single degree pair left open below 125 by the independent algebraic Newton-polygon program of Guccione, Guccione, Horruitiner, and Valqui \cite{Borisov2020,GGHV2022}. This convergence confirms that Picard-group frameworks and Newton-polygon corners detect the same geometric bottleneck, though Borisov's frameworks also stall because
```

**New:**

```latex
produces a hypothetical Keller map of degree pair \textbf{$(108, 72)$}, numerically the transpose of the single degree pair $(72, 108)$ left open below 125 by the independent algebraic Newton-polygon program of Guccione, Guccione, Horruitiner, and Valqui \cite{Borisov2020,GGHV2022}. The coincidence is not a convergence of the two programs: Borisov's framework sits at GGHV corner $(9, 27)$, which GGHV discard separately, not at the $(8, 28)$ split of GGHV Proposition 4.3. Borisov's frameworks also stall because
```

**Audit reason:** Audit P2: MISREAD. W3-BORISOV-b puts Borisov (108,72) at GGHV corner (9,27), not (8,28); the (9,27) discard is GGHV §5. No convergence with the open cell.

## CORR-9 — Figure 5 comparative matrix, Compactification row (main.tex l.1122)

**Old:**

```latex
$(108, 72)$ Three-dessin framework \cite{Borisov2014,Borisov2015,Borisov2020}
```

**New:**

```latex
$(108, 72)$ Three-dessin framework at GGHV corner $(9, 27)$ \cite{Borisov2014,Borisov2015,Borisov2020}
```

**Audit reason:** Audit P2 (Borisov scope).

## CORR-10 — Section 1, Alpöge paragraph (main.tex l.336)

**Old:**

```latex
and Lean (Blore, November 2026, checked across multiple kernels)
```

**New:**

```latex
and Lean (formalizations reported in secondary sources; the attribution to Blore, November 2026, and the cited Palomar Registry entry were not located as of 2026-11-25)
```

**Audit reason:** Audit P3: Isabelle AFP VERIFIED; Lean formalizations exist per secondary sources; "Blore"/"Palomar Registry" NOT FOUND.

## CORR-11 — Section 1, neighbouring conjectures paragraph (main.tex l.523)

**Old:**

```latex
posted by Qiyue Tang on November 6, 2026, \texttt{hexagon:2611.00156}, claims
```

**New:**

```latex
posted by Qiyue Tang on November 6, 2026, on hexagonmath.org (entry 2611.00156, a Hexagon identifier, not an arXiv identifier), claims
```

**Audit reason:** Audit P3: "hexagon:2611.00156" is a hexagonmath.org id; arXiv:2611.00156 is an unrelated cs.IT paper.

## CORR-12 — Same paragraph, Long

**Old:**

```latex
(\texttt{arXiv:2608.23777}, July 2026; formally machine-checked in Lean on Palomar Registry)
```

**New:**

```latex
(\texttt{arXiv:2608.23777}, July 2026; a Lean check on the Palomar Registry is claimed but was not located as of 2026-11-25)
```

**Audit reason:** Audit P3: Long exists and matches; "machine-checked in Lean on Palomar Registry" UNVERIFIED.

## CORR-13 — Same paragraph, Bass--Connell--Wright

**Old:**

```latex
(Bass--Connell--Wright 1982; formally verified in Lean in November 2026)
```

**New:**

```latex
(Bass--Connell--Wright 1982; a November 2026 Lean verification is claimed in the Palomar Registry entry cited here, which was not located as of 2026-11-25)
```

**Audit reason:** Audit P3: the Lean verification claim rests on the Palomar entry, NOT FOUND.

## CORR-14 — Same paragraph, Huq-Kuruvilla

**Old:**

```latex
(Irit Huq-Kuruvilla, \texttt{arXiv:2607.20968}, August 2026,
```

**New:**

```latex
(Irit Huq-Kuruvilla, \texttt{arXiv:2607.20968}, July 2026,
```

**Audit reason:** Audit P3: submitted 23 Jul 2026.

## CORR-15 — Bibliography, HuqKuruvilla2026

**Old:**

```latex
\texttt{arXiv:2607.20968v1}, August 2026.
```

**New:**

```latex
\texttt{arXiv:2607.20968v1}, July 2026.
```

**Audit reason:** Audit P3: date.

## CORR-16 — Section 2, Pinchuk paragraph (main.tex l.727)

**Old:**

```latex
(degree 25---shown by Campbell in 2011 to be the minimal $q$-degree for a Pinchuk map, down from degree 40 in another form of Pinchuk's family)
```

**New:**

```latex
(degree 25---a form circulated by van den Essen in 1994; the further claim that Campbell (2011) showed 25 to be the minimal $q$-degree for a Pinchuk map, down from degree 40 in another form of Pinchuk's family, could not be confirmed)
```

**Audit reason:** Audit P3: UNVERIFIED/likely MISSTATED; Campbell arXiv 1303.3853 mentions a degree-25 map circulated by van den Essen in 1994, no minimality theorem found.

## CORR-17 — Section 3, Jelonek paragraph (main.tex l.752)

**Old:**

```latex
(\emph{Colloquium Mathematicum} 170, 2022; corresponding to \texttt{arXiv:2011.03472} v1--v3)
```

**New:**

```latex
(\emph{Colloquium Mathematicum} 170, 2022; cf.\ the withdrawn preprint \texttt{arXiv:2011.03472})
```

**Audit reason:** Audit P3: per-version correspondence not confirmed.

## CORR-18 — Same paragraph, withdrawal note

**Old:**

```latex
(Jelonek withdrew versions 4 and 5 of \texttt{arXiv:2011.03472} due to a mistake in Section 2, explicitly noting that versions 1--3 are correct \cite{Jelonek2022}.)
```

**New:**

```latex
(The arXiv record of \texttt{arXiv:2011.03472} shows the paper withdrawn in full at version 6, September 8, 2021; the claim that only versions 4 and 5 were withdrawn and that versions 1--3 are correct could not be confirmed. The journal version is cited here \cite{Jelonek2022}.)
```

**Audit reason:** Audit P3: PARTIAL; arXiv shows whole paper withdrawn at v6 (8 Sep 2021); journal version Colloq. Math. 170 (2022) 85-90 VERIFIED.

## CORR-19 — Bibliography, Jelonek2022

**Old:**

```latex
(cf.\ \texttt{arXiv:2011.03472} v1--v3).
```

**New:**

```latex
(cf.\ \texttt{arXiv:2011.03472}, withdrawn at v6).
```

**Audit reason:** Audit P3: as CORR-18.

## CORR-20 — Section 3, fibration paragraph, example x(xy+1) (main.tex l.779)

**Old:**

```latex
($\chi = 1$, giving $\lambda_0 = 1$) \cite{Kaliman1993}.
```

**New:**

```latex
($\chi = 1$, giving $\lambda_0 = 1$); the attribution of this example to Kaliman (1993) could not be confirmed, so no source is given for it here.
```

**Audit reason:** Addendum A2: Kaliman attribution for the example UNVERIFIED/likely misattributed (C); mathematics checked in SymPy. Kaliman kept for fibre irreducibility (next paragraph, correct). No replacement citation invented.

## CORR-21 — Bibliography, Palais1959

**Old:**

```latex
\emph{Trans.\ Amer.\ Math.\ Soc.}\ 92 (1959), 125--141.
```

**New:**

```latex
\emph{Trans.\ Amer.\ Math.\ Soc.}\ 92 (1959), 125--141 (global inverse theorem on pp.\ 128--129).
```

**Audit reason:** Addendum A1: correct paper; page range pp. 128-129.

## CORR-22 — Bibliography, Palomar2026

**Old:**

```latex
Palomar Registry entry \texttt{PALOMAR-2026-11-06-000008}, November 6, 2026.
```

**New:**

```latex
Palomar Registry entry \texttt{PALOMAR-2026-11-06-000008}, November 6, 2026 (not located as of 2026-11-25).
```

**Audit reason:** Audit P3: NOT FOUND.

## CORR-23 — Bibliography, Tang2026

**Old:**

```latex
\texttt{hexagon:2611.00156v1}, November 6, 2026.
```

**New:**

```latex
hexagonmath.org preprint 2611.00156v1 (not an arXiv identifier), November 6, 2026; v2, November 16, 2026.
```

**Audit reason:** Audit P3: Hexagon id; v1 6 Nov, v2 16 Nov 2026.

## CORR-24 — Figure 4 headline (main.tex l.928)

**Old:**

```latex
Proven Planar Lower Bounds Reach \textbf{Algebraic Degree 105, Topological Degree 6, and GCD 16}
```

**New:**

```latex
Proven Planar Lower Bounds: a Counterexample Needs \textbf{Algebraic Degree $\ge 105$, Topological Degree $\ge 6$, and GCD $\ge 16$}
```

**Audit reason:** Addendum A5: no numerical error; headline mixed "excluded up to" with "must be at least". Degrees <=104 excluded (Thuy Nguyen), so a counterexample needs degree >=105.

## CORR-25 — Section 5.1, hybrid direction 1 (Borisov/Stein factorization), last sentence (main.tex l.1176)

**Old:**

```latex
provides a concrete benchmark uniting Borisov's geometry with GGHV's surviving degree pair \cite{Borisov2020,GGHV2022}.
```

**New:**

```latex
provides a concrete benchmark for Borisov's geometry; since that framework sits at GGHV corner $(9, 27)$, a separate benchmark is needed for GGHV's surviving degree pair $(72, 108)$ \cite{Borisov2020,GGHV2022}.
```

**Audit reason:** Audit P2 (Borisov scope): the (108,72) three-dessin framework sits at GGHV corner (9,27), so it does not unite with GGHV's surviving pair. Found during the page-by-page check of the corrected render.

## Non-text changes (fonts, preamble, title block)

- Font block of `main.tex` (l.1–176, Latin Modern / FIX-5 font lines) replaced by a commented preamble: Noto Sans (text, real Bold/Italic/BoldItalic faces, no FakeBold), Noto Sans Mono (code, Scale 0.88), Noto Sans Math v3.000 (math, Scale 1.0), Fira Sans as luaotfload fallback for text glyphs, Fira Math by codepoint range for math glyphs Noto Sans Math lacks.
- Old tcolorbox title banner (main.tex l.296–313) replaced by `\maketitle` in the format of `combined_paper_final_2026-11-22.tex`: his title kept verbatim; the old kicker and subtitle moved into the subtitle lines; author block Brandon D. McCrary / Independent Researcher / ORCID 0009-0008-2804-7165; magenta (`neonmagenta` FF10F0) repository box labelled "Related Computation and Lean Records"; date "November 2026; corrected edition, November 25, 2026".
- The three opening paragraphs (main.tex l.317/319/321) moved verbatim, with CORR-10 applied, into the `abstract`, followed by hrule + table of contents + new page.
- All other style (colours, titlesec, fancyhdr, captions, figframe, tcolorboxes, TikZ) and every FIX-1..FIX-10 kept unchanged.
- FIX-11 (layout only): Noto Sans is wider than the previous font, so Table 1 no longer fits beside text and moves to a float page. Added `\clearpage` before Subsection 4.6 so its heading is not orphaned from Table 1, `placeins` with a `\FloatBarrier` before Section 5 so the table stays inside Section 4, and top-aligned float pages (`\@fptop=0pt`). Page 17 ends part-empty as a result.

## CORR-26 — Palomar records read directly (2026-11-29)
Old (l.285): "recorded as accepted by the Lean, nanoda and con-ron kernels; … as reported by Wolfram MathWorld and qed.bot; the registry record itself was not read directly here".
New: "status `registered`, built with Lean `v4.35.0-rc3` and rechecked by the independent nanoda and con-ron kernels, permitted axioms propext, Quot.sound and Classical.choice, as stated in the registry's machine-readable record".
Reason: both JSON records load (HTTP 200) and match. Note: the record lists nanoda and con-ron as kernels; Lean is the build toolchain.

## CORR-27 — PalomarPoisson2026 title (2026-11-29)
Old: "The Poisson conjecture is false: a Lean proof". New: "fc-poisson-2" (title as registered). Source: `PALOMAR-2026-11-01-000002-v1.json`, field `title`.
