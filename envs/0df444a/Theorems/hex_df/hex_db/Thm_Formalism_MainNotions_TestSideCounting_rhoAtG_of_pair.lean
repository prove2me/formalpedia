-- Prove2me | Theorems.hex_df.hex_db.Thm_Formalism_MainNotions_TestSideCounting_rhoAtG_of_pair
-- name    : Formalism.MainNotions.TestSideCounting.rhoAtG_of_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:48:43.767466+00:00
-- url     : https://prove2.me/theorems/dfdb3b05-f976-5ad4-a05e-8882574bcd86
-- title:
--   Test Side Counting: rho At G of pair
-- statement:
--   The Test Side Counting construction uses the rho At G of pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RhoAtGOfPair.lean#L74-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RhoAtGOfPair.lean#L74-L220

import Definitions.hex_88.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTop
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge
import Definitions.hex_1d.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RhoAtGOfPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
set_option maxHeartbeats 1600000

theorem Formalism.MainNotions.TestSideCounting.rhoAtG_of_pair (D : Formalism.BasicNotions.D7) {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf]
    [Algebra O Kf] {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} (h : HidaSetting p n' W Qq O Kf ι σ j w) {m : ℕ}
    (r : ℕ) (TT : Finset (Fin n')) (d : Fin n' → ℕ) (rest lam : Fin n' → Fin (m + 1) → ℤ) (hlam : lam = flW d + rest)
    (hdr : IsDominant rest) (c0 loss : ℕ) (hord : ordMax r rest ≤ loss) (bK : ℝ) (e : Edge W Qq (m + 1))
    (he : IsEdge p n' r e) (Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf (flW (m := m) d)))
    (hP : PairAt p n' ι σ w r TT d rest lam c0 bK e Θ) :
    ∃ κ : ℕ, (κ : ℝ) ≤ bK ∧ RhoAtG p n' ι σ w r TT d rest lam c0 loss κ e Θ := by sorry
