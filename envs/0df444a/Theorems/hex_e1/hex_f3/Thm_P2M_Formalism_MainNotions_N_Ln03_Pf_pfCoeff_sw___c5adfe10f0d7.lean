-- Prove2me | Theorems.hex_e1.hex_f3.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_pfCoeff_sw___c5adfe10f0d7
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_pfCoeff_sw___c5adfe10f0d7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:48:19.410275+00:00
-- url     : https://prove2.me/theorems/e1f3250f-7a71-506f-8d43-569665aacf36
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf pf Coeff sw   c5adfe10f0d7: P2 M Formalism Main Notions N Ln03 Pf pf Coeff sw   c5adfe10f0d7
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf pf Coeff sw   c5adfe10f0d7 construction uses the P2 M Formalism Main Notions N Ln03 Pf pf Coeff sw   c5adfe10f0d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfCoeff.lean#L267-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfCoeff.lean#L267-L268

import Definitions.hex_37.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordStepsOf
import Definitions.hex_a5.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_pfCoeff_sw___c5adfe10f0d7 (i : ZMod n) (g₀ : PowerSeries O →ₐ[O] PowerSeries O) (a : LetA O n) :
    pfCoeff_sw i (letγ g₀ a) = letγ g₀ (pfCoeff_sw i a) := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«pfCoeff_sw_γ» := P2M_Formalism_MainNotions_N_Ln03_Pf_pfCoeff_sw___c5adfe10f0d7
