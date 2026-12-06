-- Prove2me | Theorems.hex_fb.hex_ba.Thm_GlobalTheory_UnitLemma_InvAlg_ClRel_eq_of_mk_eq
-- name    : GlobalTheory.UnitLemma.InvAlg.ClRel.eq_of_mk_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:12:25.693652+00:00
-- url     : https://prove2.me/theorems/fbbae5ce-393c-5a89-aff3-a6d6a3880c1d
-- title:
--   Cl Rel: eq of mk eq
-- statement:
--   The Cl Rel construction uses the eq of mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormOfClassOfFixedUnitsEq.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormOfClassOfFixedUnitsEq.lean#L10-L27

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_27.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOfClassOfFixedUnitsEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.InvAlg GlobalTheory.UnitLemma.InvAlg.ClRel

theorem GlobalTheory.UnitLemma.InvAlg.ClRel.eq_of_mk_eq : ∀ (K : GlobalTheory.UnitLemma.UQ) (B : GlobalTheory.UnitLemma.InvAlg K) (x y : {x : B.Aˣ // B.σ (x : B.A) = x}), (Quot.mk _ x : B.Cl) = Quot.mk _ y → ∃ a : B.Aˣ, (y.1 : B.A) = x.1 * (a * B.σ a) := by sorry
