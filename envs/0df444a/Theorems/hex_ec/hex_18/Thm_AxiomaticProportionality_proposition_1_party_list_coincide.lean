-- Prove2me | Theorems.hex_ec.hex_18.Thm_AxiomaticProportionality_proposition_1_party_list_coincide
-- name    : AxiomaticProportionality.proposition_1_party_list_coincide
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:19.51248+00:00
-- url     : https://prove2.me/theorems/ec187e68-51e6-5c30-b466-0a72145aebbd
-- title:
--   Proposition 1 — on party-list instances LQ = PJR = PJR+ = EJR = EJR+ = Core
-- statement:
--   Let $\mathcal I$ be a party-list instance. Then $\mathrm{LQ}(\mathcal I)=\mathrm{PJR}(\mathcal I)=\mathrm{PJR+}(\mathcal I)=\mathrm{EJR}(\mathcal I)=\mathrm{EJR+}(\mathcal I)=\mathrm{Core}(\mathcal I)$.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
--   - reading: deviating groups N′ of the core, FJR and FPJR (no non-emptiness stated) → N′ non-empty; reason: the empty group is (β, ∅)-cohesive (and deviates with T = ∅ for the core), which would make every committee violate the notion; the cited sources and all of the paper's arguments use non-empty groups
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Proposition 1, printed p. 6 (PDF p. 7); proof printed p. 21

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_de.hex_f9.Def_AxiomaticProportionality_JRNotions

namespace AxiomaticProportionality

/-- **Proposition 1** (arXiv:2605.04612v1, printed p. 6, PDF p. 7; proof printed p. 21, PDF p. 22).
On a party-list instance `I`, `LQ(I) = PJR(I) = PJR+(I) = EJR(I) = EJR+(I) = Core(I)`. -/
theorem proposition_1_party_list_coincide (I : Instance) (hI : I.IsPartyList) :
    I.LQ = PJR I ∧ PJR I = PJRPlus I ∧ PJRPlus I = EJR I ∧ EJR I = EJRPlus I ∧
      EJRPlus I = Core I := by sorry

end AxiomaticProportionality
