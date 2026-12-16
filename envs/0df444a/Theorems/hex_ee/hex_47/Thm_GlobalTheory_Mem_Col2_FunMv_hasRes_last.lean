-- Prove2me | Theorems.hex_ee.hex_47.Thm_GlobalTheory_Mem_Col2_FunMv_hasRes_last
-- name    : GlobalTheory.Mem.Col2.FunMv.hasRes_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T06:47:40.944916+00:00
-- url     : https://prove2.me/theorems/ee471494-307d-597b-b714-da9a5de5ac70
-- title:
--   Fun Mv: has Res last
-- statement:
--   The Fun Mv construction uses the has Res last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelPrimeFunctionalsEqMovedLevelFunctionals.lean#L75-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelPrimeFunctionalsEqMovedLevelFunctionals.lean#L75-L90

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Definitions.hex_68.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfLastCoordinateDilationOnePrime
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Definitions.hex_7a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeFunctionalsEqMovedLevelFunctionals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FunMv
open GlobalTheory.Mem.Dil GlobalTheory.Mem.Col2.DilPt
open scoped TensorProduct

theorem GlobalTheory.Mem.Col2.FunMv.hasRes_last {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (y k : GL (Fin n) (AfE F E)) (v : HeightOneSpectrum (𝓞 F)) (P : HeightOneSpectrum (𝓞 E)) (hP : P.under (𝓞 F) = v)
    (x : Sp E n) (r : Fin n) (b : 𝓞 E ⧸ P.asIdeal) (cj : Fin n → 𝓞 E ⧸ P.asIdeal)
    (hk : ∀ j, HasRes P (adAt F P ((k⁻¹ : GL (Fin n) (AfE F E)).1 r j)) (if j = r then b else 0))
    (hy : ∀ j, HasRes P (psi v P hP (prV (E := E) v (GlobalTheory.Mem.Col2.pullV y x j))) (cj j)) :
    HasRes P (adAt F P (GlobalTheory.Mem.Col2.pullV (y * k) x r)) (b * cj r) := by sorry
