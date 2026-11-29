# Catalan-word strict peaks: prior-resolution screening

Screened on **29 November 2026**. **Disposition: prior resolution found; stop
new proof and formalization work on the stated all-length target.** This is a
source-comparison record, not a new result, proof audit, or publication package.

## Decisive primary source

**ProgramComputer**, *Real zeros and strict interlacing for strict peaks in
Catalan words*, preprint dated **25 November 2026**, **Theorem 1**:

- [Pinned manuscript PDF](https://github.com/ProgramComputer/open-math-research/blob/312293aa850010e9d9509d6850a482b9c7b7966f/topics/catalan-word-peaks/catalan-strict-peaks.pdf).
- [Publication PR #62](https://github.com/ProgramComputer/open-math-research/pull/62),
  merged into that project's `main` on **26 November 2026**.
- [Pinned Lean endpoint](https://github.com/ProgramComputer/open-math-research/blob/312293aa850010e9d9509d6850a482b9c7b7966f/topics/catalan-word-peaks/lean/CatalanStrictPeaksAllInterlacing.lean#L39).
- [Author-linked proof archive](https://doi.org/10.5281/zenodo.24552076).

The PDF was downloaded and its actual theorem, definitions, and completion
section read; the conclusion is not inferred only from a search snippet. The
proposer's live [Catalan families page](https://www.symmetricfunctions.com/realRootedCatalan.htm#catalanWordPeaksRealRooted)
also states this as a theorem, attributing it to ProgramComputer, and the
[open-problems page](https://www.symmetricfunctions.com/realRootedOpenProblems.htm)
now says the earlier conjecture is known with strict consecutive interlacing.

## Exact target match and orientation

The manuscript defines a Catalan word by nonnegative integer letters,
$`w_1=0`$, and $`w_{i+1}\leq w_i+1`$. A strict peak is an index
$`1<i<n`$ with $`w_{i-1}<w_i>w_{i+1}`$. It defines
$`C_n(t)=\sum_w t^{\mathrm{pk}(w)}`$ and $`C_0(t)=1`$. This is the requested
strict interior statistic, not the plateau-permitting peak statistic.

Its coefficient identity, equation (2), is the requested one:

```math
C_n(t)=\sum_{k=0}^{\lfloor(n-1)/2\rfloor}
\frac{1}{n-k}\binom{n-k}{k}
\binom{2n-3k}{n-2k-1}(t-1)^k,
\qquad n\geq1.
```

The source convention agrees with
$`C_0=C_1=1`$, $`C_2=2`$, $`C_3=4+t`$, $`C_4=9+5t`$, and
$`C_5=22+19t+t^2`$, the short-peak array A116424.

**Theorem 1** states that all zeros of every row are simple and negative and
that the degree is

```math
m_n=\max\left(0,\left\lfloor\frac{n-1}{2}\right\rfloor\right).
```

Write the zeros as $`-q_{n,j}`$, where
$`0<q_{n,1}<\cdots<q_{n,m_n}`$. Its exact consecutive ordering is

```math
q_{n+1,j}\lt q_{n,j}\lt q_{n+1,j+1}.
```

The first inequality is asserted for $`1\leq j\leq m_n`$; the second for
those indices also satisfying $`j+1\leq m_{n+1}`$. Thus it proves both
requested clauses for all lengths, with the constant rows handled by empty
root lists. It proves more than non-strict real-rootedness/interlacing.

**Parity correction:** for $`m\geq1`$, the degrees at lengths
$`2m`$ and $`2m+1`$ are $`m-1`$ and $`m`$. The degree increases on
**even-to-odd** transitions, not odd-to-even. The definition and degree formula
are unchanged.

## Proof scope and verification limits

The manuscript is a nine-page written proof, not merely an asymptotic claim.
Sections 2–6 establish uniform analytic bounds and compare the closest,
middle, and farthest roots. Section 7 states that the analytic argument
covers pairs whose old length is at least **150**. Its exact rational
finite verification covers rows **0 through 150** and the **150** consecutive
pairs beginning below 150, so the ranges overlap rather than leave a gap.
The finite method uses rational Sturm division and signed Euclidean chains,
not floating-point root plots. The manuscript also reports an independent
coefficient enumeration and signed Sturm–Tarski check through row 151.

The pinned Lean file was read. Its endpoint
`CatalanStrictPeaks.strict_peaks_all_lengths` asserts both complete negative
root enumerations and strict interlacing at every natural-number length.
The publication PR reports a successful integrated replay and axiom audit.
**This screening did not independently audit the analytic proof, run its
finite verifier, replay Lean, inspect all imported definitions, or verify
the Zenodo archive.** The source is a public preprint with a reported
formalization; no journal-refereed status is asserted here. No later
rebuttal or gap report appeared in the bounded issue/PR pages read.

## Enumerative source: convention and numbering

Jean-Luc Baril, Pamela E. Harris, Kimberly J. Harry, Matt McClinton, and
José L. Ramírez, *Enumerating runs, valleys, and peaks in Catalan words*:

- [arXiv:2404.05672v1](https://arxiv.org/html/2404.05672v1), submitted
  **8 April 2024**, Theorem **5.1**, specialized to $`\ell=1`$.
- *The Art of Discrete and Applied Mathematics* **8**(2), P2.07 (2025),
  published online **19 March 2025**;
  [DOI](https://doi.org/10.26493/2590-9770.1794.fc5),
  [journal PDF](https://adam-journal.eu/index.php/ADAM/article/download/1794/1621).

An $`\ell`$-peak is a subword $`a(a+1)^\ell b`$ with $`a\geq b`$.
For $`\ell=1`$ this is a **short peak**, exactly the strict interior peak
under the Catalan rise constraint. The paper's unqualified peak statistic
sums over plateau lengths and is different. The short-peak table explicitly
identifies A116424 and has the matching initial rows. This source supplies
enumeration, not the all-length zero theorem.

There is a citation-number discrepancy worth preserving: live SymCat says
**[BHHM+25, Thm. 18]**, whereas both arXiv v1 and the journal PDF actually
retrieved label the generating-function statement **Theorem 5.1**. The
formula and short-peak specialization, rather than the number alone, fix
the source identity. The earlier local checkpoint's description of
“published Theorem 18” should not be treated as independently verified
journal numbering.

## Bounded search and duplicate check

The fresh repository refs inspected were
[`main` at f58b5be5](https://github.com/usehoplite/solved-conjectures/commit/f58b5be56e1e9dae20f08c559ff863d82795f5ed)
and
[`research` at 4dbbfd88](https://github.com/usehoplite/solved-conjectures/commit/4dbbfd88e062d988fd36eb21d1ec548e2314373e).
Their root `AGENTS.md` files agree; no nested `AGENTS.md` or `CLAUDE.md`
was present on `research`.

1. Repository searches covered `Catalan peak`, `Alexandersson`, `A116424`,
   `2404.05672`, and `UDUU` across relevant Markdown, Lean, and Python files
   on both refs. The older
   [checkpoint](../../docs/alexandersson-catalan-peaks-research.md) still says
   no solution is claimed; that status is stale against the live source.
   The `research` ref also has `research/catalan-peaks/README.md` and
   `research/alexandersson-catalan-peaks/EVENTUAL-ZEROS.md`. The latter
   proves only sufficiently-large-length results with an ineffective
   cutoff, explicitly not an all-length resolution. ProgramComputer
   credits this earlier approach and supplies the effective completion.
2. The fresh web query was **`"Catalan" "peaks" "real-rooted"
   "interlacing"`**. It returned the live theorem and the stale repository
   checkpoint. Both live SymCat pages and the primary proof were then read.
3. The connected fork's bounded issue search returned **“repository has
   disabled issues”**; its all-state PR search for `Catalan` returned no
   matches. The relevant public upstream
   [issue #59](https://github.com/1337isnot1337/solved-conjectures/issues/59)
   was read separately. It remains open but contains ProgramComputer's
   **26 November 2026** all-length resolution comment with the manuscript,
   pinned Lean endpoint, and archive links. Its open state is not evidence
   that the theorem is unsolved. External PR #62 is merged, not an active
   unfinished proof claim. Owner-scoped thread discovery found only this
   screening and its coordinating task for the target.
4. Earlier research notes record searches for the exact sequence,
   Catalan-word short peaks, `UDUU` in Dyck paths, and neighboring
   real-rootedness results. Those are historical search records, not fresh
   negative results from this screening. They distinguish Wang–Zhang's
   fixed-`UD`, `UUD`-marked Dyck family and big-descents polynomials with
   different initial rows. Neither is being substituted for the target.
   Planned further sequence/zero, short-peak, `UDUU`, and hypergeometric
   searches were **not continued after the exact prior resolution was
   confirmed**. Generic Narayana or similarly named peak theorems are not
   the reason for the stop decision.

**Handoff:** retain this as a prior-resolution record in the research
dossier. Do not count the theorem as a new discovery, duplicate its proof,
or start a formalization campaign. No new proof work, root-document edits,
issue mutation, or PR was performed for this screening.
