-- Prove2me | Theorems.hex_f9.hex_35.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_jumpsLet__aba9bb0b6626
-- name    : P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_jumpsLet__aba9bb0b6626
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:53:10.502054+00:00
-- url     : https://prove2.me/theorems/f935f6e1-f9d6-5560-b7f6-6c08e12fa78c
-- title:
--   P2 M Formalism Main Notions N Pv Local Length Bound rk jumps Let  aba9bb0b6626: P2 M Formalism Main Notions N Pv Local Length Bound rk jumps Let  aba9bb0b6626
-- statement:
--   The P2 M Formalism Main Notions N Pv Local Length Bound rk jumps Let  aba9bb0b6626 construction uses the P2 M Formalism Main Notions N Pv Local Length Bound rk jumps Let  aba9bb0b6626 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/RkMultVNonneg.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/RkMultVNonneg.lean#L72-L77

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable [NeZero n] (W : LocWach PD LL O v n)
variable {d : ℕ} {T₁ T₂ : LocLat G Qp LL O} {F : LatHom T₁.L T₂.L} {b : ZMod n → ℕ} {S η m : ℕ}

theorem P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_jumpsLet__aba9bb0b6626 (hS : Formalism.MainNotions.RamifiedCoefficientChains.SetCS W d T₁ T₂ F b S η m) :
    Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T₁ (boxM d b S η) (boxH d b S η) := by sorry

alias «Formalism».«MainNotions».«N».«Pv».«LocalLengthBound».«rk_jumpsLet₁» := P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_jumpsLet__aba9bb0b6626
