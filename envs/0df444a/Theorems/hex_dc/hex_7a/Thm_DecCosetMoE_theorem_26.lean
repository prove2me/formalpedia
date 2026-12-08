-- Prove2me | Theorems.hex_dc.hex_7a.Thm_DecCosetMoE_theorem_26
-- name    : DecCosetMoE.theorem_26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:07:18.881463+00:00
-- url     : https://prove2.me/theorems/dc7a2a7b-bb70-56f2-b1bc-ed5512a5dd98
-- title:
--   Theorem 26 (Point-function copy protection from IDD-generalized UPO)
-- statement:
--   Let $D$ be QPT-samplable over $X_\lambda=\{0,1\}^{\ell_{in}}$ with $\tilde H_\infty(D_\lambda)\in\omega(\log\lambda)$. If there is a UPO scheme for polynomial-size circuits satisfying $\mathrm{ID}_D$-generalized UPO security and iO-security, then point functions with point sampled from $D_\lambda$ have a copy-protection scheme satisfying identical-challenge point-function security with respect to $D$.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - generalization: one fixed universal gate set (implicit) → every gate set G; reason: the statement holds for each gate set, in particular for the fixed one
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - reading: GenPuncture / Correlated-Puncture with all circuits "padded to the same size" (pp. 58–59) → a puncturing kit: deterministic polynomial-time constructions with the functionality of eqs. (64), (67), outputs of one common size for replacement circuits of bounded size, correlated puncturing with b_B = b_C = 0 (resp. 1) equal to the padded base circuit (resp. GenPuncture); reason: the paper treats these circuits as canonical; Lemma 9's proof uses the two identities
--   - generalization: the canonical circuits P_{A+s} (and P_{m,r}, Q_0, Q_1) → any deterministic polynomial-time circuit construction with that functionality and a size depending only on λ (and the hard-coded circuits' sizes); reason: the paper fixes no circuit; the canonical one is an instance
--   - reading: "a UPO scheme for polynomial-size circuits" → a UPO scheme for circuits X_λ → {0,1} padded to the kit's common size (with room for constant replacement circuits), secure for the class of such circuits keyed by descriptions; reason: point functions and the replacement circuits of the proof are of this kind
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Theorem 26, p. 93

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Theorem 26 (Copy protection for point functions from IDD-generalized UPO)**
(arXiv:2608.18841v2, Theorem 26, p. 93). Let `D` be a QPT-samplable distribution over
`X_λ = {0,1}^{ℓin(λ)}` with `H̃∞(D_λ) ∈ ω(log λ)`. Suppose there is a UPO scheme for
polynomial-size circuits (here: `X_λ → {0,1}`, padded to the kit's common size) satisfying
`ID_D`-generalized UPO security and iO-security. Then point functions with point sampled from
`D_λ` (as circuits from any valid point-function builder fitting the common size) have a
copy-protection scheme satisfying identical-challenge point-function security with respect to
`D` (Definition 26). -/
theorem theorem_26 (G : GateSet) (lin : ℕ → ℕ) (hlin : PolyBounded lin) (Ds : QAlg G)
    (hDs : SamplesX Ds lin) (hent : SuperLogR fun lam => minEnt (Ds.outDist noO (unary lam)))
    (P : PunctKit) (hP : P.Valid lin) (hPs : PolyBounded P.size)
    (hPm : ∀ lam, lin lam + 1 ≤ P.muBound lam) (U : UPOScheme)
    (hU : U.IsUPO G (paddedClass (circClass lin fun _ => 1) P))
    (hgen : GenUPOSecure G U (circClass lin fun _ => 1) P (diagDist fun l => Ds.outDist noO (unary l)))
    (hio : IOSecureUPO G U (paddedClass (circClass lin fun _ => 1) P))
    (pt : Str → BCirc) (sz : ℕ → ℕ) (hpt : PointBuilder.Valid pt lin sz)
    (hfit : ∀ lam, sz lam ≤ P.size lam) :
    ∃ CP : UPOScheme, IsCP G CP (fun lam C => ∃ y : Str, y.length = lin lam ∧ C = pt y) ∧
      PFSecure G CP pt Ds := by sorry

end DecCosetMoE
