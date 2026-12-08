-- Prove2me | Theorems.hex_f0.hex_5e.Thm_DecCosetMoE_theorem_29
-- name    : DecCosetMoE.theorem_29
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:08:03.276302+00:00
-- url     : https://prove2.me/theorems/f05ed181-4611-55b5-9de3-27f659f90855
-- title:
--   Theorem 29 (Oracular unpredictability-style copy protection for identical challenges)
-- statement:
--   Let $\tilde H_\infty(D_\lambda)\in\omega(\log\lambda)$ and $m\in\omega(\log\lambda)$. If Circ is two-point unpredictability-style puncturable w.r.t. $(D_{Circ},\mathrm{Samp}_{IDD})$ and $\Pi$ satisfies $\mathrm{ID}_D$-generalized UPO security, then $CP_\Pi$ satisfies oracular unpredictability-style copy-protection security w.r.t. $(D_{Circ},\mathrm{Samp}_{IDD})$.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - generalization: one fixed universal gate set (implicit) → every gate set G; reason: the statement holds for each gate set, in particular for the fixed one
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - reading: GenPuncture / Correlated-Puncture with all circuits "padded to the same size" (pp. 58–59) → a puncturing kit: deterministic polynomial-time constructions with the functionality of eqs. (64), (67), outputs of one common size for replacement circuits of bounded size, correlated puncturing with b_B = b_C = 0 (resp. 1) equal to the padded base circuit (resp. GenPuncture); reason: the paper treats these circuits as canonical; Lemma 9's proof uses the two identities
--   - encoding: quantum superposition oracle access to C and C\x* → the bit oracle O(x, 1^j) = bit j of (0 ∥ f(x)) (⊥ ↦ 1) through oracle-query gates; reason: equivalent to standard superposition access up to polynomial overhead
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Theorem 29, p. 96

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Theorem 29 (Oracular unpredictability-style copy protection for identical challenges)**
(arXiv:2608.18841v2, Theorem 29, p. 96). Let `H̃∞(D_λ) ∈ ω(log λ)` and `m = ℓout ∈ ω(log λ)`.
Suppose `Circ` is two-point unpredictability-style puncturable with respect to
`(D_Circ, Samp_IDD)` and the UPO scheme `Π` satisfies `ID_D`-generalized UPO security (with the
generalized puncturing obtained from `Puncture` and programming, p. 92). Then `CP_Π` satisfies
oracular unpredictability-style copy-protection security with respect to `(D_Circ, Samp_IDD)`. -/
theorem theorem_29 (G : GateSet) (K : KeyedClass) (hK : K.PolySize) (Dk Ds Samp : QAlg G)
    (hDk : ∀ lam, ∀ k ∈ (Dk.outDist noO (unary lam)).support, k ∈ K.keys lam)
    (hDs : SamplesX Ds K.lin) (hent : SuperLogR fun lam => minEnt (Ds.outDist noO (unary lam)))
    (hSamp : IsSampIDD Samp Ds) (hm : SuperLog K.lout)
    (punct : BCirc → List Str → BCirc) (sz : ℕ → ℕ) (hpunct : UnpPuncturable G K Dk Samp punct sz)
    (U : UPOScheme) (P : PunctKit) (hP : P.Valid K.lin) (hfit : P.Fits K) (hPs : PolyBounded P.size)
    (hkit : KitFromPunct P punct) (hU : U.IsUPO G (paddedClass K P))
    (hgen : GenUPOSecure G U K P (diagDist fun l => Ds.outDist noO (unary l))) :
    UnpCPSecure G true (cpPi U P) K Dk Samp := by sorry

end DecCosetMoE
