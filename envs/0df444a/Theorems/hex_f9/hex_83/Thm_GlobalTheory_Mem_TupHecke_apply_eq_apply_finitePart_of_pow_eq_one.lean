-- Prove2me | Theorems.hex_f9.hex_83.Thm_GlobalTheory_Mem_TupHecke_apply_eq_apply_finitePart_of_pow_eq_one
-- name    : GlobalTheory.Mem.TupHecke.apply_eq_apply_finitePart_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:53:46.680355+00:00
-- url     : https://prove2.me/theorems/f9833180-2667-51b8-a038-6c2a93b6e8bd
-- title:
--   Tup Hecke: apply eq apply finite Part of pow eq one
-- statement:
--   The Tup Hecke construction uses the apply eq apply finite Part of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedEqOneOfLe.lean#L180-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedEqOneOfLe.lean#L180-L195

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TupHecke
variable {L : Type} [Field L] [NumberField L]
variable {G : Type} [CommGroup G]

theorem GlobalTheory.Mem.TupHecke.apply_eq_apply_finitePart_of_pow_eq_one [IsTotallyComplex L] (ψ : Ideles L →* G) {n : ℕ} (hn : 0 < n) (h : ∀ a, ψ a ^ n = 1)
    (a : Ideles L) : ψ a = ψ (incl L (finP L a)) := by sorry
