# Perfect powers in homogeneous prime cyclotomic forms

This archive contains the Lean formalization of the paper by Chang Liu. Start with [Aligned.lean](CyclotomicForms/Aligned.lean). Its final theorem is
     
    CyclotomicForms.Aligned.classification : CyclotomicForms.ClassificationTheorem

The target is unchanged. [Defs.lean](CyclotomicForms/Defs.lean) defines the form, the domain, the signs and the families. [Main.lean](CyclotomicForms/Section12/Main.lean) defines the three-way classification and the full target. The latter also requires totality for every index m ≥ 2 in the exceptional family and infinitely many distinct positive primitive pairs. The prime p and exponent n are natural numbers. The variables x, y and z are integers. The two last arguments of IsSolution are ε and n, in that order.

## Verification

Use the toolchain specified in lean-toolchain and the dependency versions in lake-manifest.json. Run the following from this directory with elan, Lake and Git available. The initial dependency download requires a network connection. The certificate modules can take considerable time on a clean build.

    lake exe cache get
    sh verify_aligned.sh
    lake env lean VerifyStatement.lean

[VerifyStatement.lean](VerifyStatement.lean) is a separate file to run after the library build. It applies the main theorem with the solution conditions, the three families and the sign choices expanded. It checks totality, infinitude, exact integer division, the fractional identity, all six propositions, all seven lemmas and the real norm square in Section 3. The five cases of Lemma 4.3 instantiate the dyadic argument for the individual fields. The file also checks both coordinates in Lemma 6.4 and the two rational point groups in Lemma 7.1. It prints the axiom dependencies of all 27 theorems it proves. None of these checks is an input to the main proof. The equation, target and proof library are unchanged from the aligned edition.

The wrapper runs the library build, [Audit.lean](Audit.lean), [Examples.lean](Examples.lean), and leanchecker on Section12, Squares and Aligned. It ends by running [CheckPaper.lean](CheckPaper.lean). For an incremental check after a successful build use

    lake env lean "$PWD/CyclotomicForms/Aligned.lean"
    lake env lean "$PWD/CheckPaper.lean"

The wrapper stops at the first error. The project-wide axiom check rejects project axioms and dependencies outside propext, Classical.choice and Quot.sound. Audit.lean counts auxiliary declarations too. The component checks by leanchecker replay the selected modules only. The Lean proof terms perform the finite checks. No PARI/GP or Python output is assumed as an axiom. Scripts for generating selected data and for testing earlier routes are retained for reproducibility. Running these scripts is optional.

## Guide to the proof

| Paper | Proof in the namespace CyclotomicForms |
| --- | --- |
| 1 | IsSolution.reduceExponent, exponent_cases, IsSolution.cyclotomic_splitting |
| 2 | Section2.global_comparison, Section2.Envelope.bound |
| 3 | Aligned.large_square, Section3.trivial_ge11_three |
| 4 | Aligned.small_square, Aligned.proposition4_1 |
| 5 | Section5.fourth_height, Section8.seven_rational_box, Aligned.proposition5_1 |
| 6 | Aligned.cubic, Aligned.proposition6_1 |
| 7 | three_iff, exceptional_iff, quinticFamily_total, positivePairs_infinite, Section5.no_fourth |
| 8 | Section3.trivial_cubic_11, Section8.seven_odd_prime |
| 9 | Section9.trivial_five_eleven, Section9.clear13, Section9.troublesome17, Section9.troublesome19, Section9.trivial_prime_ge23 |
| 10 | Section10.trivial_five_five |
| 11 | Section11.trivial_five_seven |
| 12 | Aligned.branches, Aligned.support, Aligned.classification |
| 13 | CheckPaper.lean, proof-map.tsv |

[proof-map.tsv](proof-map.tsv) records each printed Lean identifier, including repetitions. Line numbers are one-based in the matching TeX and Lean archives. The module providing the name is resolved by Lean. The role is assigned by following the constants occurring in types and values through modules in CyclotomicForms and OAI.

* **main** records a dependency of the new classification, including the theorem itself.
* **proposition** records an additional dependency of the exact interfaces for Propositions 4.1, 5.1 and 6.1, including the interfaces themselves.
* **other** identifies a separate supporting result, definition or explanatory reference outside those traversals.

CheckPaper.lean checks the required branches and excludes the earlier classification and the older reduction to nine triples from these proof paths. The earlier unconditional theorem CyclotomicForms.classification remains available in Section12.Classification, the module that also supplies the five Ready instances. The older conditional reductions and experiments are part of the library's history. The entry point for the paper is Aligned.classification. A dependency relation includes the type of a declaration. It does not prove that two sentences have identical meaning.

See [OAI-SOURCE.md](OAI-SOURCE.md), [OAI-LICENSE](OAI-LICENSE) and OAI-4.35.patch for the upstream spectral comparison code. The manuscript acknowledges AI generation and previous mathematical work. Its historical attributions and English explanations require separate review.

## Matching the two archives

The optional Python 3 check reads the TeX ZIP without extracting it. It verifies the source hashes, the order and locations of all printed Lean references, and the source locations in proof-map.tsv. The last argument also cross-checks the module names and roles against the output of CheckPaper.lean. Run these commands with the TeX ZIP in the parent directory.

    lake env lean "$PWD/CheckPaper.lean" > checked.log
    python3 check_sources.py ../Chang-Liu-Perfect-Powers-Source.zip checked.log
