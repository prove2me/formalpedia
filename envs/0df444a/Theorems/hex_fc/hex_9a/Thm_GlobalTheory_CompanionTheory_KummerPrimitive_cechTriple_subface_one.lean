-- Prove2me | Theorems.hex_fc.hex_9a.Thm_GlobalTheory_CompanionTheory_KummerPrimitive_cechTriple_subface_one
-- name    : GlobalTheory.CompanionTheory.KummerPrimitive.cechTriple_subface_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:27:19.576154+00:00
-- url     : https://prove2.me/theorems/fc9a155d-ee9d-55e9-b787-6debe768e7c6
-- title:
--   Kummer Primitive: cech Triple subface one
-- statement:
--   The Kummer Primitive construction uses the cech Triple subface one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechTripleSubfaceZero.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechTripleSubfaceZero.lean#L88-L91

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_86.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechTripleSubfaceZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KummerPrimitive
variable (hC : CechPt) {Y X : Scheme.{0}} (f : Y ⟶ X) {V V' : Scheme.{0}}
include hC

theorem GlobalTheory.CompanionTheory.KummerPrimitive.cechTriple_subface_one (b c e : V ⟶ Y) (h : b ≫ f = c ≫ f) (h' : c ≫ f = e ≫ f) (hs : 1 + 1 ≤ 2) :
    (pt2 f b c e h h').sub 1 1 hs = pt1 f c e h' := by sorry
