-- Prove2me | Theorems.hex_e4.hex_37.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_local
-- name    : Formalism.MainNotions.N.Ln34.UnivLinkPf.univLinkPf_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:08:50.27723+00:00
-- url     : https://prove2.me/theorems/e4379b5a-26db-5343-b489-a7135d978ae6
-- title:
--   Univ Link Pf: univ Link Pf local
-- statement:
--   The Univ Link Pf construction uses the univ Link Pf local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPfB.lean#L186-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPfB.lean#L186-L276

import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
import Definitions.hex_d9.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UnivLinkPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.N.Ln34.UnivLinkPf.univLinkPf_local [StrongRankCondition O] {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (hc₁ : IsCrys PD T₁.ρ) (hc₂ : IsCrys PD T₂.ρ) (hK : W.ClKNat)
    {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} {π' Eπ : LetA O n} {h' M σ κ y₁ S η m : ℕ}
    {c : ZMod n} {up : (K →ₐ[Qp] LL) → Bool} {b : (K →ₐ[Qp] LL) → ℕ}
    {α : FrA W π' Eπ h' M c} {β : FrB W π' Eπ h' M c}
    (hβα : ∀ y hy x hx, β T₂ ⟨y, hy⟩ = mkLA W T₂ π' Eπ h' M c x hx →
      α T₂ ⟨x, hx⟩ = mkP W T₂ π' Eπ h' M c (((PD.p : ℕ) : O) ^ (2 * σ) • y)
        ((LamPS W T₂ Eπ h' c).smul_mem _ hy))
    (hMF : ModelF W T₂ Pt π' Eπ h' M c α β) (hM : 1 ≤ M)
    (hR₁ : InvLift W T₁ π' Eπ h' M σ c) (hR₂ : InvLift W T₂ π' Eπ h' M σ c)
    (hC₁ : ClassMap W T₁ π' Eπ h' M c) (hC₂ : ClassMap W T₂ π' Eπ h' M c)
    (hk : KapPi W c S h' κ up b)
    (hU1 : FirstPropositionFrame W F Pt π' Eπ h' M c S η m up b β) (hL : HypL (PD := PD) F S η m h' up b)
    (hU2 : SecondPropositionFree W T₂ Pt π' Eπ h' c)
    (hU3 : ThirdPropositionSlot W F Pt π' Eπ h' M S up b c y₁ α) :
    ∃ s₀ : Finset (G → T₂.V), s₀.card ≤ finrank K₀ K * (finrank K₀ K + 1) * m ∧
      (s₀ : Set (G → T₂.V)) ⊆ latticeFiniteCocycles PD T₂.L ∧
      ∀ x ∈ JZ W T₂ π' Eπ h' M c, ((PD.p : ℕ) : O) ^ (σ + (2 * σ + κ + y₁)) • x ∈
        F.ImF PD ⊔ Submodule.span O (s₀ : Set (G → T₂.V)) := by sorry
