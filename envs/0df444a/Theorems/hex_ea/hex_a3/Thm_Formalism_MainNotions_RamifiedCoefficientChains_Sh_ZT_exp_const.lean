-- Prove2me | Theorems.hex_ea.hex_a3.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_exp_const
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT.exp_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:25:11.382581+00:00
-- url     : https://prove2.me/theorems/eaa3591c-623f-5286-b3c5-edcc193382ef
-- title:
--   ZT: exp const
-- statement:
--   The ZT construction uses the exp const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingHypothesesOfCrystalline.lean#L524-L555
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingHypothesesOfCrystalline.lean#L524-L555

import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_79.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingHypothesesOfCrystalline
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX TCase IsTrunc InI IsSer IsRem eY PolesFin TTool2 THor)
open Formalism.MainNotions.LiftingTheory (qp pk CaseA)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W} {T : LocLat G Qp LL O}

theorem Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT.exp_const (hA : CaseA W) (hR : Formalism.MainNotions.RamifiedCoefficientChains.Sh.ExpRules W) (hT : IsCrys PD T.ρ) {i : ZMod n} {ζ : LL}
    (hζ : IsPrimitiveRoot ζ PD.p) {z : W.DD T} {a : LetA O n} (hx : a • z ∈ W.N T) {K X : ℕ}
    (U : PowerSeries LL) (hU : IsUnit U) (hlev : W.lev i ζ a = PowerSeries.X ^ K * U)
    (C : T.V ⊗[Qp] BdR)
    (hTH : (∀ r : ℤ, r < 0 → W.levN T i ζ ⟨a • z, hx⟩ r = 0) ∧
      ∀ r : ℕ, r < K + X → W.levN T i ζ ⟨a • z, hx⟩ (r : ℤ) = PowerSeries.coeff r (W.lev i ζ a) • C)
    {d : ℤ → T.V ⊗[Qp] BdR} (hd : Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsExp W T i ζ z d) :
    ∀ s : ℤ, s < X → d s = if s = 0 then C else 0 := by sorry
