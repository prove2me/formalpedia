-- Prove2me | Theorems.hex_e0.hex_ff.Thm_GlobalTheory_FnEmb_mk_le_aleph0_of_finiteType
-- name    : GlobalTheory.FnEmb.mk_le_aleph0_of_finiteType
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:54:26.169554+00:00
-- url     : https://prove2.me/theorems/e0ffc74d-9d3a-5475-a50d-f13023a92953
-- title:
--   Fn Emb: mk le aleph0 of finite Type
-- statement:
--   The Fn Emb construction uses the mk le aleph0 of finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticVarietyEmbedsComplex.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticVarietyEmbedsComplex.lean#L37-L40

import Mathlib
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyEmbedsComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Cardinal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open GlobalTheory GlobalTheory.FnEmb

theorem GlobalTheory.FnEmb.mk_le_aleph0_of_finiteType (A : Type) [CommRing A] [Algebra.FiniteType ℤ A] : #A ≤ ℵ₀ := by sorry
