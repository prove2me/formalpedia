-- Prove2me | Theorems.hex_fa.hex_25.Thm_PhotonicLXEB_proposition_5
-- name    : PhotonicLXEB.proposition_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:46.759465+00:00
-- url     : https://prove2.me/theorems/fa25bcba-44a1-5cee-a98d-7f9a1b499e80
-- title:
--   Proposition 5: closed form of the uniformly squeezed Gaussian Boson Sampling reference value
-- statement:
--   Let $n=2N$, $1\le d\le m$, $r>0$, and $\rho$ the normalized $n$-particle restriction of $d$ single-mode squeezed states with common squeezing $r$ and $m-d$ vacuum modes. Then
--   $$\mathrm{LXE}^{(2N)}_{\mathrm{ref}}(\rho)=N!^2\sum_{j=0}^N\frac{4N-4j+1}{4N-2j+1}\,\frac{\binom{2j}j\binom{2N-2j}{N-j}^2(\frac{d-1}2)_j(\frac d2+N)_{N-j}}{\binom{4N-2j}{2N-j}(\frac d2)_N(\frac m2)_j(\frac{m+1}2)_{2N-j}}.$$
--
--   Differences from the source:
--   - reading: |r⟩ = exp((r/2)[(a†)² − a²])|0⟩ (Eq. (9)) → |r⟩ through its Fock expansion; reason: standard expansion of the squeezed vacuum; the operator exponential on Fock space is not formalized
--   - reading: squeezing parameter left implicit → the statement holds for every common squeezing r > 0; reason: the paper fixes an arbitrary r and notes independence of r
-- source:
--   arXiv:2604.15258v2, Proposition 5, p. 14

import Mathlib
import Definitions.hex_cc.hex_bf.Def_PhotonicLXEB_gbs
import Definitions.hex_43.hex_86.Def_PhotonicLXEB_poch

namespace PhotonicLXEB

/-- **Proposition 5**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2,
Proposition 5, Eq. (58), p. 14. Let `n = 2N` and let `ρ` be the normalized `n`-particle restriction
of `1 ≤ d ≤ m` single-mode squeezed states with common squeezing `r > 0` and `m − d` vacuum modes.
Then `LXE^{(2N)}_ref(ρ) = N!² Σ_{j=0}^{N} (4N − 4j + 1)/(4N − 2j + 1) ·`
`C(2j, j) C(2N − 2j, N − j)² ((d−1)/2)_j (d/2 + N)_{N−j} /`
`(C(4N − 2j, 2N − j) (d/2)_N (m/2)_j ((m+1)/2)_{2N−j})`. -/
theorem proposition_5 (m d N : ℕ) (r : ℝ) (hd : 1 ≤ d) (hdm : d ≤ m) (hr : 0 < r) :
    lxeRef (gbsState m d N r) =
      (Nat.factorial N : ℝ) ^ 2 *
        ∑ j ∈ Finset.range (N + 1),
          (4 * (N : ℝ) - 4 * j + 1) / (4 * (N : ℝ) - 2 * j + 1) *
            ((Nat.choose (2 * j) j : ℝ) * (Nat.choose (2 * N - 2 * j) (N - j) : ℝ) ^ 2 *
                poch (((d : ℝ) - 1) / 2) j * poch ((d : ℝ) / 2 + N) (N - j) /
              ((Nat.choose (4 * N - 2 * j) (2 * N - j) : ℝ) * poch ((d : ℝ) / 2) N *
                poch ((m : ℝ) / 2) j * poch (((m : ℝ) + 1) / 2) (2 * N - j))) := by sorry

end PhotonicLXEB
