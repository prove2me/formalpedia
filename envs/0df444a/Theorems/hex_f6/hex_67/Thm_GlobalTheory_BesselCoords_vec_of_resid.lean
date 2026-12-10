-- Prove2me | Theorems.hex_f6.hex_67.Thm_GlobalTheory_BesselCoords_vec_of_resid
-- name    : GlobalTheory.BesselCoords.vec_of_resid
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T13:21:52.076563+00:00
-- url     : https://prove2.me/theorems/f6674265-97f8-5c34-9c0d-eb457cbe8a36
-- title:
--   Bessel Coords: vec of resid
-- statement:
--   The Bessel Coords construction uses the vec of resid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselCharacterRealPlaceUnipotentEqTrace.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselCharacterRealPlaceUnipotentEqTrace.lean#L62-L65

import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_6a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicUnitaryRealMulFiniteDecomposition
import Definitions.hex_14.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicStripSetMeasurableReadOnRealPart
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_1d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselCharacterRealPlaceUnipotentEqTrace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.BesselCoords
open GlobalTheory.BesselChar
variable {R : Type} [CommRing R] {n r : ℕ}

theorem GlobalTheory.BesselCoords.vec_of_resid {M : Matrix (Fin n) (Fin n) R} {E : Matrix (Fin n) (Fin r) R} {z : Fin n → R} {b : Fin r → R}
    (h : (M - 1) *ᵥ z - E *ᵥ b = 0) : M *ᵥ z = z + E *ᵥ b := by sorry
