-- Prove2me | Theorems.hex_ef.hex_c6.Thm_GlobalTheory_HolDict_OrthFr_tor_mem
-- name    : GlobalTheory.HolDict.OrthFr.tor_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:16:31.166219+00:00
-- url     : https://prove2.me/theorems/efc664da-0851-5c29-bf1f-b09ca7f7cfc9
-- title:
--   Orth Fr: tor mem
-- statement:
--   The Orth Fr construction uses the tor mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDiscreteSeriesModelsUnitarilyEquivale.lean#L94-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDiscreteSeriesModelsUnitarilyEquivale.lean#L94-L107

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_de.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometricIntertwinerOfMatrixCoeffEq
import Definitions.hex_df.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorMatrixCoeffHolomorphicTypeStatement
import Definitions.hex_6c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormalStatement
import Definitions.hex_ac.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeEqZeroOfTorusLawAtOneStatement
import Definitions.hex_28.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDiscreteSeriesModelsUnitarilyEquivale
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_HolDict_Lowering_tor_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict
variable {n : ℕ} {Hm : Mt n}

theorem GlobalTheory.HolDict.OrthFr.tor_mem {q : ℕ} {x : Mt n} (h : OrthFr Hm q x) (s : Fin n → ℝ) :
    x * diagonal (fun a => Complex.exp ((s a : ℂ) * Complex.I)) * x⁻¹ ∈ Formalism.QuantumDeterminants.UH Hm := by sorry
