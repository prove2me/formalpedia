-- Prove2me | Theorems.hex_f9.hex_3e.Thm_DecCosetMoE_lemma_9
-- name    : DecCosetMoE.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:07:52.173265+00:00
-- url     : https://prove2.me/theorems/f93e9f08-0953-558a-8651-450b228dc3b5
-- title:
--   Lemma 9 (Correlated UPO implies generalized UPO)
-- statement:
--   For $\kappa(\lambda)=\lambda^c$, $c>0$, $\kappa$-entropic correlated UPO security implies $D_X$-generalized UPO security for every QPT-samplable distribution $D_X$ over challenge pairs whose two marginals have min-entropy at least $\kappa(\lambda)$; in particular, for every QPT-samplable $D$ on $X_\lambda$ with $\tilde H_\infty(D)\ge\kappa(\lambda)$, it implies $D^2$-generalized and $\mathrm{ID}_D$-generalized UPO security.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - generalization: one fixed universal gate set (implicit) → every gate set G; reason: the statement holds for each gate set, in particular for the fixed one
--   - reading: GenPuncture / Correlated-Puncture with all circuits "padded to the same size" (pp. 58–59) → a puncturing kit: deterministic polynomial-time constructions with the functionality of eqs. (64), (67), outputs of one common size for replacement circuits of bounded size, correlated puncturing with b_B = b_C = 0 (resp. 1) equal to the padded base circuit (resp. GenPuncture); reason: the paper treats these circuits as canonical; Lemma 9's proof uses the two identities
--   - encoding: a QPT-samplable distribution D_X → the output distribution of a QPT sampler (QAlg) of well-formed pairs (x_B, x_C) ∈ X_λ²; reason: QPT-samplable means exactly this
--   - generalization: for a UPO scheme Π → for every scheme description, without validity or efficiency hypotheses; reason: the proof identifies the two experiments and uses no property of Π
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Lemma 9, p. 60

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Lemma 9 (Relation to prior UPO notions)** (arXiv:2608.18841v2, Lemma 9, p. 60). For
`κ(λ) = λ^c` (`c > 0`), `κ`-entropic correlated UPO security implies `D_X`-generalized UPO security
for every QPT-samplable distribution `D_X` over challenge pairs whose two marginals have
min-entropy at least `κ(λ)`. In particular, for every QPT-samplable `D` on `X_λ` with
`H̃∞(D) ≥ κ(λ)`, it implies `D²`-generalized and `ID_D`-generalized UPO security. -/
theorem lemma_9 (G : GateSet) (c : ℝ) (hc : 0 < c) (U : UPOScheme) (K : KeyedClass) (P : PunctKit)
    (hU : CorrUPOSecure G U K P fun lam => (lam : ℝ) ^ c) :
    (∀ Dx : QAlg G,
      (∀ lam, ∀ ω ∈ (Dx.outDist noO (unary lam)).support, ω = tup [comp ω 0, comp ω 1] ∧
        (comp ω 0).length = K.lin lam ∧ (comp ω 1).length = K.lin lam) →
      (∀ lam : ℕ, (lam : ℝ) ^ c ≤ avgMinEnt (Dx.outDist noO (unary lam)) (fun ω => comp ω 0) (fun _ => []) ∧
        (lam : ℝ) ^ c ≤ avgMinEnt (Dx.outDist noO (unary lam)) (fun ω => comp ω 1) (fun _ => [])) →
      GenUPOSecure G U K P (jointDX Dx)) ∧
    ∀ Ds : QAlg G, SamplesX Ds K.lin →
      (∀ lam : ℕ, (lam : ℝ) ^ c ≤ minEnt (Ds.outDist noO (unary lam))) →
        GenUPOSecure G U K P (prodDist fun l => Ds.outDist noO (unary l)) ∧
          GenUPOSecure G U K P (diagDist fun l => Ds.outDist noO (unary l)) := by sorry

end DecCosetMoE
