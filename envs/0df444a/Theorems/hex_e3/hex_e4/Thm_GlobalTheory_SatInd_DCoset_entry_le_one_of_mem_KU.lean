-- Prove2me | Theorems.hex_e3.hex_e4.Thm_GlobalTheory_SatInd_DCoset_entry_le_one_of_mem_KU
-- name    : GlobalTheory.SatInd.DCoset.entry_le_one_of_mem_KU
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:35:52.417294+00:00
-- url     : https://prove2.me/theorems/e3e496fc-c382-58c2-8bc8-08d3fd6425fe
-- title:
--   DCoset: entry le one of mem KU
-- statement:
--   The DCoset construction uses the entry le one of mem KU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryDoubleCosetFiniteLeftCosets.lean#L133-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryDoubleCosetFiniteLeftCosets.lean#L133-L141

import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_97.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd
noncomputable section
open GlobalTheory GlobalTheory.SatInd GlobalTheory.SatInd.DCoset
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.SatInd.DCoset.entry_le_one_of_mem_KU {σ : K →+* K} {n : ℕ} {a : GU σ n} (ha : a ∈ KU σ n) (i j : Fin n) :
    (Valued.v : Valuation K (WithZero (Multiplicative ℤ)))
      (((a : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j) ≤ 1 := by sorry
