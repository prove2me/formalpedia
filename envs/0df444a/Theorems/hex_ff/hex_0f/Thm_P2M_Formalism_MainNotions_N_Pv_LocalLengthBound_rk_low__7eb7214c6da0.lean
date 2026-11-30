-- Prove2me | Theorems.hex_ff.hex_0f.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_low__7eb7214c6da0
-- name    : P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_low__7eb7214c6da0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:53:10.713028+00:00
-- url     : https://prove2.me/theorems/ff0fcb08-6ee6-5f6f-92ea-397a2c87e541
-- title:
--   P2 M Formalism Main Notions N Pv Local Length Bound rk low  7eb7214c6da0: P2 M Formalism Main Notions N Pv Local Length Bound rk low  7eb7214c6da0
-- statement:
--   The P2 M Formalism Main Notions N Pv Local Length Bound rk low  7eb7214c6da0 construction uses the P2 M Formalism Main Notions N Pv Local Length Bound rk low  7eb7214c6da0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/RkFilLevEq.lean#L132-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/RkFilLevEq.lean#L132-L172

import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable [NeZero n] (W : LocWach PD LL O v n)
variable {d : ℕ} {T₁ T₂ : LocLat G Qp LL O} {F : LatHom T₁.L T₂.L} {b : ZMod n → ℕ} {S η m : ℕ}

theorem P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_low__7eb7214c6da0 (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL) (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL)
    (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) (hS : Formalism.MainNotions.RamifiedCoefficientChains.SetCS W d T₁ T₂ F b S η m) (i : ZMod n)
    (hi : (i.val + d) % 2 = 0) (a : ℤ) (ha : a ≤ -((b i + S : ℕ) : ℤ)) :
    Formalism.MainNotions.DeltaInvariantLattices.ιDi W T₂ i ≤ Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 a := by sorry

alias «Formalism».«MainNotions».«N».«Pv».«LocalLengthBound».«rk_low₂» := P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_low__7eb7214c6da0
