-- Prove2me | Theorems.hex_e3.hex_8f.Thm_GlobalTheory_UnitaryTriSplit_fstA_idemInf
-- name    : GlobalTheory.UnitaryTriSplit.fstA_idemInf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:30:00.388484+00:00
-- url     : https://prove2.me/theorems/e38fcc68-b916-5ca5-9be8-64649e3524e8
-- title:
--   Unitary Tri Split: fst A idem Inf
-- statement:
--   The Unitary Tri Split construction uses the fst A idem Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLocalFactorFinitePlace.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLocalFactorFinitePlace.lean#L30-L30

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPlaceDecomposition
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_da.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesLeftStatement
import Definitions.hex_7c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesRightStatement
import Definitions.hex_37.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLocalFactorFinitePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open GlobalTheory GlobalTheory.UnitaryTriSplit
open Matrix GlobalTheory.UnitaryPlaceSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnitaryTriSplit.fstA_idemInf : fstA F (idemInf F) = 1 := by sorry
