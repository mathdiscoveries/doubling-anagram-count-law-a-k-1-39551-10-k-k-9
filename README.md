# Doubling-Anagram Count Law (Lean 4 Formalization)

This standalone Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization proves **2 of 2** compared theorems in `comparator.json` unconditionally. The pure-kernel proofs in `Solution.lean` and the library use only the standard axioms `{propext, Classical.choice, Quot.sound}`, with zero `sorry`, zero `native_decide` and zero external Lean barriers. `Challenge.lean` contains two intentional Palomar Comparator `sorry` placeholders.

- **Result page:** <https://mathdiscoveries.org/results/doubling-anagram-count-law-a-k-1-39551-10-k-k-9>
- **Credit:** Generated and checked by AI systems.
- **Referee status:** No human mathematician has yet refereed the proof.

## Mathematical Summary

In base $10$, let $A(k)$ be the number of $k$-digit integers $n$ (nonzero leading digit) such that $2n$ is again a $k$-digit integer whose digits are a rearrangement of the digits of $n$; for example $2 \cdot 125874 = 251748$.

1. **Count law (`anagramCount_asymptotic`, `C0`).**
   $$
   \lim_{k \to \infty} \frac{A(k)\, k^{9/2}}{10^k}
     = C = \frac{2}{5}\,(2\pi)^{-9/2}\,\sqrt{\frac{1600000000000}{8613}} .
   $$
   The same theorem gives $1.39551 < C < 1.39552$. This covers base $10$ and the multiplier $2$ only, and no rate of convergence is claimed.
2. **Covariance determinant (`covMatrix_det`, `C2`).** The long-run covariance matrix $\Sigma = \Gamma_0 + \Gamma_1 + \Gamma_1^{\mathsf T}$ of the digit-count difference per position of the doubling carry chain (a rational $9 \times 9$ matrix) has $\det \Sigma = 8613 / 1600000000000$, the reciprocal of the number under the square root in $C$.

The proof writes the normalized count $A(k + 1) / 10^{k+1}$ as $(2\pi)^{-9}$ times the integral over $[-\pi, \pi]^9$ of the first coordinate obtained by applying $k$ copies of a $2 \times 2$ carry-transfer operator to the leading-digit vector (equivalently, $A(k + 1)$ equals $10^{k+1}/(2\pi)^9$ times that integral), bounds that coordinate by a Gaussian on the whole box, proves a local limit for it at scale $k^{-1/2}$, and evaluates the resulting Gaussian integral through an explicit rational $LDL^{\mathsf T}$ factorization of $\Sigma$.

## Compared Theorems (`comparator.json`)

| Claim | Theorem | Scope |
|---|---|---|
| `C0` | `DoublingAnagram.anagramCount_asymptotic` | $A(k)\,k^{9/2}/10^k \to C$ as $k \to \infty$ (`Filter.Tendsto` along `Filter.atTop` on $\mathbb{N}$), and $1.39551 < C < 1.39552$. |
| `C2` | `DoublingAnagram.covMatrix_det` | `Matrix.det` of the rational $9 \times 9$ covariance matrix equals $8613 / 1600000000000$. |

## Verification Scope

- **Kernel checking** uses `lake build` to compile `DoublingAnagram`, `Challenge`, and `Solution` under Lean `v4.35.0` + Mathlib `v4.35.0`.
- **Axiom checking** in `DoublingAnagram/Verify.lean` runs `#print axioms` on **139 explicitly listed theorems and lemmas** in `DoublingAnagram`, including both compared theorems (`C0` and `C2`) and the supporting lemma `limitConstant_bounds`. Only the standard axioms `{propext, Classical.choice, Quot.sound}` are allowed, with zero `sorryAx` or `Lean.ofReduceBool`.
- **Specification sanity checks** in `DoublingAnagram/Sanity.lean` use `Challenge` as their only project import and provide 15 standalone affirmative and negative tests covering every project-local definition in `Challenge.lean`. Both compared theorems are closed propositions with no hypotheses, so no hypothesis-satisfiability witness applies to them.
- **Statement-fidelity audit:** Documented in `DoublingAnagram/fidelity.json`.
- **Note on Palomar Comparator:** Mechanical Palomar Comparator verification runs in the Palomar submission pipeline after submission.

## Prior Work

- OEIS A159827, “a(n) = number of n-digit terms in A023086.” (Zak Seidov, 2009), tabulates the counts $A(k)$ for small $k$ (through 11 digits, including zero at length 1) and states no asymptotic formula.
- OEIS A023086 lists the solutions under the title “Numbers k such that k and 2*k are anagrams.”
- Benjamin V. Holt, *On Permutiples Having a Fixed Set of Digits* (`arXiv:1511.02033`), *A Method for Finding All Permutiples with a Fixed Set of Digits from a Single Known Example* (`arXiv:2312.02056`), *Finding Permutiples of a Known Base and Multiplier* (`arXiv:2411.10859`), *Utilizing Symmetry in Finding New Permutiples from Known Examples* (`arXiv:2504.17158`), and *A Multigraph Characterization of Permutiple Strings* (`arXiv:2505.11414`, 2025) address the structure of permutiples. The first four were screened by abstract. The fifth describes labelled walks on carry states.
- Loïc Hervé and Françoise Pène, *The Nagaev-Guivarc'h method via the Keller-Liverani theorem*, Bull. Soc. Math. France 138 (2010), 415–489 (`doi:10.24033/bsmf.2594`) provide background on Fourier-operator local limit theorems for Markov chains.

The growth law itself was not found in the searches logged for this finding.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
