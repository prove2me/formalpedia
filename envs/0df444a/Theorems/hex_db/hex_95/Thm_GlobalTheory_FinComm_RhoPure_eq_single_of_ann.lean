-- Prove2me | Theorems.hex_db.hex_95.Thm_GlobalTheory_FinComm_RhoPure_eq_single_of_ann
-- name    : GlobalTheory.FinComm.RhoPure.eq_single_of_ann
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:34:51.397619+00:00
-- url     : https://prove2.me/theorems/db959eed-1413-5601-88a3-b5ae104ec88a
-- title:
--   Rho Pure: eq single of ann
-- statement:
--   The Rho Pure construction uses the eq single of ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepPureTensorLocal.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepPureTensorLocal.lean#L16-L37

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_f5.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepPureTensorLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FinComm GlobalTheory.FinComm.RhoPure
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.FinComm.RhoPure.eq_single_of_ann (v : Pl F) (a : AF F) (h : ∀ u : AF F, evFin F v u = 0 → u * a = 0) :
    a = LinearMap.inr F (Ainf F) (Af F) (singleFin v (evFin F v a)) := by sorry
