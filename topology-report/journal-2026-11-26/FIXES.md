# FIXES.md — render-only edits to Brandon's topology report (2026-11-25)

Source: Brandon's message 08:48 CST 2026-11-25 (runtime message 85f577e7-3b09-4b29-94f9-94776322d97e).
`main_original.tex` is the verbatim save: 137,221 chars, md5 `76045c01347b954e60738214b753c410`, equal to the md5 of the message body.
`main.tex` is the compiled file (md5 `bfe34a967c5fb61b943f59b738ddd462`). `main.pdf`: 21 pages, md5 `9d582ba0b0d3cae41d0a5e85ea4e47d1`.

Toolchain: LuaHBTeX 1.24.0 (TeX Live 2026), conda env `jacobian-conjecture-2d`. Final two passes: exit 0, 0 errors, 0 "Missing character", 0 Overfull \hbox, 0 undefined references or citations.

**No claim, wording, number or citation was changed.** Every edit is a package, a font, spacing, or scaling change. All edits are tagged `FIX-n` in main.tex.

## Environment changes (not source edits)
- Installed `tcolorbox`, `titlesec`, `pdfcol` into the env's TeX Live with `tlmgr`. They were missing, and compilation stopped at `tcolorbox.sty not found`.
- Fonts: Noto Sans, Fira Sans/Mono/Math and Latin Modern Math are present in the env. The system's `Noto Sans Math` (/usr/share/fonts/truetype/noto/NotoSansMath-Regular.ttf) has **no OpenType MATH table**, so unicode-math cannot use it as the math font. All math therefore renders in Latin Modern Math, the source's own last fallback. This was already the case before any fix. Nothing was installed for this.

## Source edits
| Fix | Problem | Edit |
|---|---|---|
| FIX-1 | `\arrayrulecolor` undefined (fatal), Figure 1 scorecards | `\usepackage{colortbl}` after xcolor |
| FIX-2 | Nested `tabularx` inside the outer `tabularx` broke the body scan ("Extra }"), fatal | Each inner scorecard tabularx wrapped in `{...}` |
| FIX-3 | Math in section titles made hyperref's bookmark builder fail on `\infty` ("Improper alphabetic constant"), fatal | `\pdfstringdefDisableCommands{\def\infty{∞}\def\mathbb#1{#1}\def\mathrm#1{#1}}`, which affects PDF bookmarks only |
| FIX-4 | fancyhdr: headheight 15pt too small | headheight set to 21.3pt |
| FIX-5 | U+21E2 ⇢ (`\dashrightarrow`, 8×) missing from Latin Modern Math | `\setmathfont{latinmodern-math.otf}` (the font already in use), then `\setmathfont[range={"21E2}]{FiraMath-Regular.otf}` for that one glyph |
| FIX-6 | Figure 1, JC row, n=2 cell: "Open—sole complex dim" wrapped with normal-size leading and spilled into the Hessian row | `\par` before the closing brace, so the wrap uses \tiny leading |
| FIX-7 | Prose lines running into the right margin (largest 117pt: Plastock integral, §2.1) | `\setlength{\emergencystretch}{3em}` |
| FIX-8a | Figure 3: "Type 2 chain" label overprinted the panel subtitle | node moved below the chain, (2.90,5.52)[above] → (2.90,5.30)[below] |
| FIX-8b | Figure 3: target-panel `$L_\infty$` label overprinted "Target" | node moved below the line, (11.00,1.39)[above] → (10.75,1.36)[below] |
| FIX-8c | Figure 3: red Jelonek curve ran through its own caption label | same curve shape, y compressed into 0.62–1.24 |
| FIX-9 | Six tikzpictures wider than their frame (Figure 1 matrix 5.4pt; Figure 2 tiers 1–3 12.5pt each; Figure 3 2.7pt; Figure 4 9.9pt over) | each wrapped in `\resizebox{\linewidth}{!}{...}`, about 1–3% shrink |
| FIX-10 | Valette–Valette display (§3.5) 15.8pt wider than the text | `equation*` → `multline*`, same formula on two lines |

## Visual inspection
Every page was rendered with pdftoppm (`render_final/page-NN.png`, 80 dpi; `final_pair_NN.png` two-up). The Figure 1 cell, Figure 3 and Figure 2 were also checked at 200–250 dpi.
- No figure overlaps or overflows its frame after the fixes. This covers the status matrix, the scorecards, the three tier diagrams, the resolution diagram, the three bar-chart panels and Table 1.
- Content oddities seen during rendering were left as written, for the claim audit:
  - Figure 4's title says "Algebraic Degree 105" while Panel A's bars say "104 → deg ≥ 105".
  - The bibliography has **102** `\bibitem`s, not 90.

## Full diff (`diff -u main_original.tex main.tex`)
```diff
--- main_original.tex	2026-11-25 15:02:54.419523639 +0000
+++ main.tex	2026-11-25 15:19:04.033883591 +0000
@@ -161,6 +161,11 @@
       }%
     }%
   }
+  % FIX-5: system Noto Sans Math has no OpenType MATH table, so unicode-math falls back to
+  % Latin Modern Math, which lacks U+21E2 (\dashrightarrow). Take that one glyph from Fira Math.
+  % Latin Modern Math is set explicitly (it was already the font actually used for all math).
+  \setmathfont{latinmodern-math.otf}
+  \IfFontExistsTF{FiraMath-Regular.otf}{\setmathfont[range={"21E2}]{FiraMath-Regular.otf}}{}
 \else
   % Fallback path for XeLaTeX (compile with LuaLaTeX for per-glyph fallback)
   \IfFontExistsTF{Noto Sans}{\setmainfont{Noto Sans}\setsansfont{Noto Sans}}{}
@@ -173,6 +178,7 @@
 % REPORT FIGURE COLOR PALETTE (Exact light-mode palette of the report figures)
 % ==============================================================================
 \usepackage{xcolor}
+\usepackage{colortbl} % FIX-1: provides \arrayrulecolor (used in Figure 2 panels)
 \definecolor{surface}{HTML}{FFFFFF}
 \definecolor{bgsubtle}{HTML}{F8F9FA}
 \definecolor{bgheader}{HTML}{F4F5F7}
@@ -244,7 +250,8 @@
 \titlespacing*{\subsection}{0pt}{12pt}{5pt}
 
 % Header & Footer
-\setlength{\headheight}{15pt}
+\setlength{\emergencystretch}{3em} % FIX-7: let paragraphs with long inline math break instead of running into the margin
+\setlength{\headheight}{21.3pt} % FIX-4: was 15pt; fancyhdr asked for >= 21.29997pt
 \pagestyle{fancy}
 \fancyhf{}
 \fancyhead[L]{\footnotesize\bfseries\color{inkprimary}Algebraic Topology and the Planar Jacobian Conjecture}
@@ -277,6 +284,7 @@
 }
 
 \usepackage[colorlinks=true, linkcolor=trueaccent, urlcolor=trueaccent, citecolor=trueaccent]{hyperref}
+\pdfstringdefDisableCommands{\def\infty{∞}\def\mathbb#1{#1}\def\mathrm#1{#1}} % FIX-3: math in section titles -> plain PDF bookmark text
 
 \begin{document}
 \pagecolor{surface}
@@ -347,7 +355,8 @@
   \vspace{6pt}
 
   % Matrix Grid in TikZ (exact geometry and styling of )
-  \noindent\begin{tikzpicture}[x=1cm, y=1cm]
+  \noindent\resizebox{\linewidth}{!}{% FIX-9: scale over-wide figure to the box width
+  \begin{tikzpicture}[x=1cm, y=1cm]
     % Column geometry: row header x=0..3.60 (w=3.60), 6 cols start at 3.72, pitch 2.22, width 2.12 -> ends at 16.94cm
     \tikzset{
       colhdr/.style={
@@ -389,7 +398,7 @@
     \def\ry{-0.64}
     \node[rowhdr] at (0, \ry) {{\scriptsize\bfseries Complex Jacobian} {\tiny\ttfamily\color{inksecondary}$\mathrm{JC}_n$}\\[-1pt]{\tiny\color{inksecondary}$\mathbb{C}^n \to \mathbb{C}^n$ ($n$ variables)}};
     \node[celltrue]  at (3.72,  \ry) {{\tiny\bfseries TRUE}\\[-1pt]{\tiny\color{truesub}Trivial (linear)}};
-    \node[cellopen]  at (5.94,  \ry) {{\tiny\bfseries OPEN}\\[-1pt]{\tiny\color{opensub}Open---sole complex dim}};
+    \node[cellopen]  at (5.94,  \ry) {{\tiny\bfseries OPEN}\\[-1pt]{\tiny\color{opensub}Open---sole complex dim\par}}; % FIX-6: \par so the wrapped 2nd line uses \tiny leading (cell overflowed into the Hessian row)
     \node[cellfalse] at (8.16,  \ry) {{\tiny\bfseries FALSE}\\[-1pt]{\tiny\color{falsesub}Alpöge 2026}};
     \node[cellfalse] at (10.38, \ry) {{\tiny\bfseries FALSE}\\[-1pt]{\tiny\color{falsesub}Via id-padding}};
     \node[cellfalse] at (12.60, \ry) {{\tiny\bfseries FALSE}\\[-1pt]{\tiny\color{falsesub}Via id-padding}};
@@ -444,7 +453,7 @@
     \node[cellfalse] at (10.38, \ry) {{\tiny\bfseries FALSE}\\[-1pt]{\tiny\color{falsesub}Cima et al.\ 1997}};
     \node[cellfalse] at (12.60, \ry) {{\tiny\bfseries FALSE}\\[-1pt]{\tiny\color{falsesub}Cima et al.\ 1997}};
     \node[cellfalse] at (14.82, \ry) {{\tiny\bfseries FALSE}\\[-1pt]{\tiny\color{falsesub}Cima et al.\ 1997}};
-  \end{tikzpicture}
+  \end{tikzpicture}}% FIX-9 end
 
   \vspace{8pt}
   \noindent{\scriptsize\bfseries\color{inksecondary}\MakeUppercase{Structural Comparison of Landmark Counterexamples}}
@@ -463,6 +472,7 @@
       {\scriptsize\color{inksecondary}Complex Jacobian Conjecture ($\mathrm{JC}_3$)}
       \vspace{3pt}{\color{borderhairline}\hrule height 0.5pt}\vspace{3pt}
       \scriptsize
+      {% FIX-2: brace-hide nested tabularx from the outer tabularx scanner
       \begin{tabularx}{\linewidth}{@{}L{2.35cm}Y@{}}
         \color{inksecondary}Component Degrees & \texttt{(7, 6, 4)} \\\arrayrulecolor{borderhairline}\midrule
         \color{inksecondary}Jacobian Det. & $\det JF = -2$ (constant; scales to $1$) \\\midrule
@@ -470,7 +480,7 @@
         \color{inksecondary}Explicit Collision & $F(0, 0, -\frac{1}{4}) = F(\pm 1, \mp\frac{3}{2}, \frac{13}{2}) = (-\frac{1}{4}, 0, 0)$ \\\midrule
         \color{inksecondary}Non-Proper Behavior & Jelonek set $S_F = \{\Delta = 0\}$ (codim $1$; empty fiber over cusp) \\\midrule
         \color{inksecondary}Verification Status & Formally verified (Isabelle/HOL \& Lean 4) \\
-      \end{tabularx}
+      \end{tabularx}}%
     \end{tcolorbox}
     &
     \begin{tcolorbox}[
@@ -482,6 +492,7 @@
       {\scriptsize\color{inksecondary}Strong Real Jacobian Conjecture ($\mathrm{RJC}_2$)}
       \vspace{3pt}{\color{borderhairline}\hrule height 0.5pt}\vspace{3pt}
       \scriptsize
+      {% FIX-2: brace-hide nested tabularx from the outer tabularx scanner
       \begin{tabularx}{\linewidth}{@{}L{2.35cm}Y@{}}
         \color{inksecondary}Component Degrees & \texttt{(10, 25)} \\\arrayrulecolor{borderhairline}\midrule
         \color{inksecondary}Jacobian Det. & $\det JF > 0$ on $\mathbb{R}^2$ (deg $30$; vanishes in $\mathbb{C}^2$) \\\midrule
@@ -489,7 +500,7 @@
         \color{inksecondary}Explicit Collision & $F(1, 0) = F(-1, -2) = (0, -1)$ \\\midrule
         \color{inksecondary}Non-Proper Behavior & Non-proper asymptotic locus $S_F$ (codim $1$) \\\midrule
         \color{inksecondary}Verification Status & Peer-reviewed (\emph{Math.\ Z.}\ 1994); symbolically verified \\
-      \end{tabularx}
+      \end{tabularx}}%
     \end{tcolorbox}
   \end{tabularx}
 \end{figframe}
@@ -590,7 +601,8 @@
     {\scriptsize\bfseries\color{inkprimary}\MakeUppercase{Tier 1 $\cdot$ Smooth / $C^1$ Maps on $\mathbb{R}^n$}} \hfill {\scriptsize\color{inksecondary}Banach, Finsler \& Foliation Regimes}
     \vspace{4pt}
 
-    \noindent\begin{tikzpicture}[x=1cm, y=1cm]
+    \noindent\resizebox{\linewidth}{!}{% FIX-9: scale over-wide figure to the box width
+    \begin{tikzpicture}[x=1cm, y=1cm]
       \node[termstart] (s1) at (1.55, 0) {{\tiny\bfseries\color{inksecondary}LOCAL HYPOTHESIS}\\[-1pt]{\scriptsize\bfseries $\det JF \neq 0$}\\[-1pt]{\tiny\color{inksecondary}$C^1$ / Finsler local diffeo.}};
       \node[bridge] (b1) at (8.15,  1.08) {{\scriptsize\bfseries Proper Map}\hfill{\tiny\color{inksecondary}Hadamard 1906 $\cdot$ Palais 1959}};
       \node[bridge] (b2) at (8.15,  0.36) {{\scriptsize\bfseries Condition (L)}\hfill{\tiny\color{inksecondary}Plastock 1974}};
@@ -619,7 +631,7 @@
         \tikz[baseline=-0.5ex]{\fill[falseaccent] (0,0) circle (0.14); \draw[white, line width=0.8pt] (-0.06,-0.06)--(0.06,0.06) (0.06,-0.06)--(-0.06,0.06);}\hspace{4pt}%
         {\scriptsize\bfseries\color{falsetext}Nollet--Xavier in $\mathbb{R}^3$} {\tiny\color{inksecondary}(Braun--Dias--Venato-Santos 2022)}%
       };
-    \end{tikzpicture}
+    \end{tikzpicture}}% FIX-9 end
   \end{tcolorbox}
 
   \vspace{4pt}
@@ -629,7 +641,8 @@
     {\scriptsize\bfseries\color{inkprimary}\MakeUppercase{Tier 2 $\cdot$ Real Polynomial Maps on $\mathbb{R}^n$}} \hfill {\scriptsize\color{inksecondary}Real Algebraic Geometry \& Semi-Algebraic Topology}
     \vspace{4pt}
 
-    \noindent\begin{tikzpicture}[x=1cm, y=1cm]
+    \noindent\resizebox{\linewidth}{!}{% FIX-9: scale over-wide figure to the box width
+    \begin{tikzpicture}[x=1cm, y=1cm]
       \node[termstart] (s2) at (1.55, 0) {{\tiny\bfseries\color{inksecondary}LOCAL HYPOTHESIS}\\[-1pt]{\scriptsize\bfseries $\det JF \neq 0$}\\[-1pt]{\tiny\color{inksecondary}Real polynomial map}};
       \node[bridge] (b1) at (8.15,  1.08) {{\scriptsize\bfseries Alg.\ Graph + Samuelson}\hfill{\tiny\color{inksecondary}Campbell}};
       \node[bridge] (b2) at (8.15,  0.36) {{\scriptsize\bfseries $\operatorname{Int}(J_m)$ Condition}\hfill{\tiny\color{inksecondary}Cima--Gasull--Mañosas 1996}};
@@ -656,7 +669,7 @@
         \tikz[baseline=-0.5ex]{\fill[falseaccent] (0,0) circle (0.14); \draw[white, line width=0.8pt] (-0.06,-0.06)--(0.06,0.06) (0.06,-0.06)--(-0.06,0.06);}\hspace{4pt}%
         {\scriptsize\bfseries\color{falsetext}$\mathrm{MYC}_3$} {\tiny\color{inksecondary}(Cima et al.\ 1997)}%
       };
-    \end{tikzpicture}
+    \end{tikzpicture}}% FIX-9 end
   \end{tcolorbox}
 
   \vspace{4pt}
@@ -666,7 +679,8 @@
     {\scriptsize\bfseries\color{inkprimary}\MakeUppercase{Tier 3 $\cdot$ Complex Polynomial Maps on $\mathbb{C}^n$}} \hfill {\scriptsize\color{inksecondary}Covering Theory, Intersection Homology \& Fibrations}
     \vspace{4pt}
 
-    \noindent\begin{tikzpicture}[x=1cm, y=1cm]
+    \noindent\resizebox{\linewidth}{!}{% FIX-9: scale over-wide figure to the box width
+    \begin{tikzpicture}[x=1cm, y=1cm]
       \node[termstart] (s3) at (1.55, 0) {{\tiny\bfseries\color{inksecondary}LOCAL HYPOTHESIS}\\[-1pt]{\scriptsize\bfseries $\det JF \in \mathbb{C}^*$}\\[-1pt]{\tiny\color{inksecondary}Complex polynomial map}};
       \node[bridge] (b1) at (8.15,  1.08) {{\scriptsize\bfseries $S_F = \emptyset$}\hfill{\tiny\color{inksecondary}Covering space + $\pi_1 = 1$}};
       \node[bridge] (b2) at (8.15,  0.36) {{\scriptsize\bfseries $IH_2(N_F) = 0$ in $\mathbb{C}^2$}\hfill{\tiny\color{inksecondary}Valette--Valette 2014}};
@@ -693,7 +707,7 @@
         \tikz[baseline=-0.5ex]{\filldraw[fill=surface, draw=openaccent, line width=1pt] (0,0.14)--(0.14,0)--(0,-0.14)--(-0.14,0)--cycle;}\hspace{4pt}%
         {\scriptsize\bfseries\color{opentext}Open Gate: $\mathrm{JC}_2$} {\tiny\color{inksecondary}(Planar Complex Equivalence, $\mathbb{C}^2$)}%
       };
-    \end{tikzpicture}
+    \end{tikzpicture}}% FIX-9 end
   \end{tcolorbox}
 \end{figframe}
 \caption{Implication bridges from local invertibility ($\det JF \neq 0$) to global invertibility across three mathematical categories. Solid blue pathways denote proved theorems; red breakpoints mark explicit counterexamples severing stronger hypotheses; orange nodes isolate the open planar complex equivalences.}
@@ -771,9 +785,11 @@
 Standard projective compactifications of $F : \mathbb{C}^2 \to \mathbb{C}^2$ discard Euclidean volume preservation ($\det JF \equiv 1$) \cite{ValetteValette2014}. To retain metric geometry at infinity, Anna Valette and Guillaume Valette (\emph{Ann.\ Inst.\ Fourier} 64(5), 2014, 2147--2163; \texttt{arXiv:1007.2394}) pull back the Euclidean metric $\rho$ on the target $\mathbb{R}^4$ to the Riemannian manifold $M_F = (\mathbb{C}^2 \setminus \operatorname{Sing} F,\, F^*\rho)$ \cite{ValetteValette2014}. Covering $M_F$ by finitely many open semi-algebraic sets $U_1, \dots, U_p$ on which $F$ is a diffeomorphism, and selecting sufficiently small Nash separation functions $\psi_1, \dots, \psi_p$ (via Mostowski's separation theorem and the Łojasiewicz inequality), they define a bi-Lipschitz embedding $h_F = (F, \psi_1, \dots, \psi_p) : M_F \to \mathbb{R}^{4 + p}$ and take its topological closure $N_F := \overline{h_F(M_F)}$ \cite{ValetteValette2014}.
 
 The resulting semi-algebraic pseudomanifold $N_F$ has only even-codimensional strata and singular locus $\operatorname{Sing}(N_F) \subset (S_F \cup K_0(F)) \times \{0\}$ \cite{ValetteValette2014}. Their main result (Theorem 3.2, 2014) proves that for a polynomial map $F : \mathbb{C}^2 \to \mathbb{C}^2$ with nonvanishing Jacobian:
-\begin{equation*}
-  F \text{ is proper (hence an automorphism)} \iff H_2(N_F; \mathbb{R}) = 0 \iff IH_2^{\bar{p}}(N_F; \mathbb{R}) = 0 \quad (\text{for any perversity } \bar{p})
-\end{equation*}
+% FIX-10: display was 15.8pt wider than the text block; same formula, broken across two lines
+\begin{multline*}
+  F \text{ is proper (hence an automorphism)} \iff H_2(N_F; \mathbb{R}) = 0 \\
+  \iff IH_2^{\bar{p}}(N_F; \mathbb{R}) = 0 \quad (\text{for any perversity } \bar{p})
+\end{multline*}
 \cite{ValetteValette2014}. Furthermore, because integration on allowable simplices induces an isomorphism $H_\infty^j(\operatorname{Reg}(N_F)) \cong IH_j^{\bar{t}}(N_F)$ between $L_\infty$-cohomology and top-perversity intersection cohomology (Theorem 1.8 / Corollary 3.4), $\mathrm{JC}_2$ is equivalent to the vanishing of $H_\infty^2(M_F)$ \cite{ValetteValette2014}. Thi Bich Thuy Nguyen, A.\ Valette, and G.\ Valette (2013, \emph{J.\ Singul.}\ 7) extended this characterization to $\mathbb{C}^n \to \mathbb{C}^n$ under the hypothesis that parts at infinity of fibers are complete intersections (with a further adaptation to $\mathbb{C}^n \to \mathbb{C}^{n-1}$ by Nguyen and Ruas 2018, \emph{Asian J.\ Math.}\ 22) \cite{NguyenValetteValette2013,NguyenRuas2018}. Crucially, however, Thuy Nguyen (2023, \emph{Matemática Contemporânea}) proved that the \textbf{real analogue fails} for Pinchuk maps, and no effective algorithm or complexity bound currently exists for computing $IH_2(N_F)$ or $H_\infty^2(M_F)$ for general Keller maps \cite{ThuyNguyen2023}.
 
 \subsection{Affine Surface Topology, Homology Planes, and $\mathbb{A}^1$-Homotopy Theory}
@@ -802,7 +818,8 @@
   {\normalsize\color{inkprimary}Resolution at Infinity Couples \textbf{Boundary Tree Topology} to Dicritical Geometry and Stein Factorization\par}
   \vspace{6pt}
 
-  \noindent\begin{tikzpicture}[x=1cm, y=1cm]
+  \noindent\resizebox{\linewidth}{!}{% FIX-9: scale over-wide figure to the box width
+  \begin{tikzpicture}[x=1cm, y=1cm]
     % Panel Z: Top-left (0..5.8, 3.3..6.5)
     \filldraw[fill=bgsubtle, draw=trueborder, rounded corners=4pt, line width=0.9pt] (0, 3.35) rectangle (5.85, 6.55);
     \node[anchor=north west, font=\scriptsize\bfseries, text=truetext] at (0.18, 6.42) {Smooth Resolution $Z = \mathbb{A}^2 \cup D$};
@@ -820,7 +837,7 @@
     \filldraw[fill=borderstrong, draw=inksecondary, line width=0.6pt] (t2a) circle (0.12) (t2b) circle (0.12) (t4a) circle (0.12);
     \filldraw[fill=openaccent, draw=opentext, line width=0.7pt] (tD1) circle (0.15) (tD2) circle (0.15);
     \node[below, font=\tiny, text=truetext] at (1.25, 4.92) {Type 1};
-    \node[above, font=\tiny, text=inksecondary] at (2.90, 5.52) {Type 2 chain};
+    \node[below, font=\tiny, text=inksecondary] at (2.90, 5.30) {Type 2 chain}; % FIX-8a: was [above] at (2.90,5.52), collided with the panel subtitle
     \node[below, font=\tiny, text=inksecondary] at (2.45, 4.24) {Type 4};
     \node[right, font=\tiny\bfseries, text=opentext] at (4.76, 5.45) {Type 3};
     \node[right, font=\tiny\bfseries, text=opentext] at (3.96, 4.25) {Dicritical};
@@ -853,8 +870,8 @@
     \filldraw[fill=surface, draw=borderhairline, rounded corners=4pt, line width=0.9pt] (10.15, 0) rectangle (16.85, 2.15);
     \node[anchor=north west, font=\scriptsize\bfseries, text=inkprimary] at (10.33, 2.02) {Target $Y = \mathbb{P}^2 = \mathbb{A}^2 \cup L_\infty$};
     \draw[trueaccent, line width=1.3pt] (10.55, 1.38) -- (16.45, 1.38);
-    \node[above, font=\tiny, text=truetext] at (11.00, 1.39) {$L_\infty$};
-    \draw[falseaccent, line width=1.35pt] (11.30, 0.35) .. controls (12.40, 1.15) and (13.30, 0.25) .. (14.40, 1.05) .. controls (15.00, 1.28) and (15.60, 0.60) .. (16.25, 0.40);
+    \node[below, font=\tiny, text=truetext] at (10.75, 1.36) {$L_\infty$}; % FIX-8b: was [above] at (11.00,1.39), collided with the panel title
+    \draw[falseaccent, line width=1.35pt] (11.30, 0.68) .. controls (12.40, 1.16) and (13.30, 0.62) .. (14.40, 1.10) .. controls (15.00, 1.24) and (15.60, 0.83) .. (16.25, 0.71); % FIX-8c: same curve, y compressed (y -> 0.62+0.6(y-0.25)) so it no longer runs through the Jelonek label
     \node[anchor=south west, font=\tiny\bfseries, text=falsetext] at (10.33, 0.12) {Jelonek curve $S_F = \bigcup \phi(E_{\text{Type }3}) \cap \mathbb{A}^2$ (escaping sheets)};
 
     % Morphism Arrows
@@ -876,7 +893,7 @@
       \tikz[baseline=-0.5ex]{\fill[openaccent] (0,0) circle (0.09);} Type 3 dicritical (maps onto $S_F$)\hspace{10pt}%
       \tikz[baseline=-0.5ex]{\fill[falseaccent] (0,0) circle (0.09);} Indeterminacy / cyclic quotient singularity%
     };
-  \end{tikzpicture}
+  \end{tikzpicture}}% FIX-9 end
 \end{figframe}
 \caption{Geometric and topological anatomy of a hypothetical non-proper planar Keller map. Blowing up indeterminacy points on the line at infinity produces a smooth compact surface bounded by a connected tree of rational curves. Dicritical curves project onto the non-properness curve inside the target plane where preimage sheets escape to infinity, while Stein factorization contracts the remaining boundary chains onto cyclic quotient singularities of a normal intermediate surface.}
 \label{fig:resolution-infinity}
@@ -978,7 +995,8 @@
   {\footnotesize\bfseries Topological Degree $N$ Excluded}\hspace{5pt}{\scriptsize\color{inksecondary}field extension degree $[\mathbb{C}(x, y) : \mathbb{C}(P, Q)]$}
   \vspace{3pt}
 
-  \noindent\begin{tikzpicture}[x=1cm, y=1cm]
+  \noindent\resizebox{\linewidth}{!}{% FIX-9: scale over-wide figure to the box width
+  \begin{tikzpicture}[x=1cm, y=1cm]
     % Plot area: x0=4.65, width=8.00 (maxX=18 -> 0.444444 cm/unit)
     \def\xzero{4.65}
     \def\unit{0.444444}
@@ -1016,7 +1034,7 @@
     \fill[openaccent] (\rx, 2.52) circle (0.07);
     \node[anchor=west, font=\scriptsize\bfseries, text=opentext] at ({\rx + 0.16}, 2.24) {Borisov (2020) frameworks};
     \node[anchor=west, font=\tiny\bfseries, text=inksecondary] at ({\rx + 0.16}, 1.92) {$\min N \ge 16$};
-  \end{tikzpicture}
+  \end{tikzpicture}}% FIX-9 end
 
   \vspace{4pt}{\color{borderhairline}\hrule height 0.5pt}\vspace{6pt}
 
```

## 2026-11-28 — outside-review fixes (branch `paper/external-review-fixes-2026-11-28-topology`, local only)
- `a503d5e`: journal source as of 2026-11-26 added unchanged. `ebfb330`: F11 define $u(f,h)$; F12 Blore attribution for the Palomar entries; F13 closed irreducible components $S_j$, empty fibre allowed. `28440e3`: Palomar bibitems state the Formal Conjectures targets; repository authorship and commits checked.

## 2026-11-29 — Palomar registry records read directly (round 2)
- Both machine-readable records fetched (`curl`, HTTP 200, `application/json`, exit 0; copies and sha256 in `research/external-review-2026-11-28/round2/`): status `registered`, Lean `v4.35.0-rc3`, kernels nanoda and con-ron, permitted axioms propext, Quot.sound, Classical.choice, challenge SHA-256 values as cited.
- l.285: the "recorded as accepted by the Lean, nanoda and con-ron kernels … not read directly here" hedge is replaced by a direct statement from the record. Bibitems PalomarDixmier2026 and PalomarPoisson2026 now cite the JSON record URL, read date and challenge hashes instead of MathWorld/qed.bot.
- PalomarPoisson2026 title corrected to "fc-poisson-2" (the registered title); the earlier "The Poisson conjecture is false: a Lean proof" is not the registry's title.
- Rebuild lualatex ×3: 0 errors / 0 undefined / 0 missing characters, 0 `??`, 0 `[?]`; 23 pp.; pages 3 and 23 viewed.
