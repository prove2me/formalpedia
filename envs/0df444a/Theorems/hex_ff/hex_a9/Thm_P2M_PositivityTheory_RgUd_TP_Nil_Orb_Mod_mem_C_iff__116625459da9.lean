-- Prove2me | Theorems.hex_ff.hex_a9.Thm_P2M_PositivityTheory_RgUd_TP_Nil_Orb_Mod_mem_C_iff__116625459da9
-- name    : P2M_PositivityTheory_RgUd_TP_Nil_Orb_Mod_mem_C_iff__116625459da9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:01:02.379688+00:00
-- url     : https://prove2.me/theorems/ffa97267-8f92-5e31-9222-d0c766ca509f
-- title:
--   P2 M Positivity Theory Rg Ud TP Nil Orb Mod mem C iff  116625459da9: P2 M Positivity Theory Rg Ud TP Nil Orb Mod mem C iff  116625459da9
-- statement:
--   The P2 M Positivity Theory Rg Ud TP Nil Orb Mod mem C iff  116625459da9 construction uses the P2 M Positivity Theory Rg Ud TP Nil Orb Mod mem C iff  116625459da9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/QuasiOrbits/ModulusSquares/HaarEqOneOfSq.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/QuasiOrbits/ModulusSquares/HaarEqOneOfSq.lean#L19-L23

import Definitions.hex_34.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_DetEqOfSurj
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_7f.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusSquares_HaarEqOneOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix Module ValuativeRel GroundTheory.Automorphic.GLnLocal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Orb PositivityTheory.RgUd.TP.Nil.Orb.Mod
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil.Orb.BModbound
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem P2M_PositivityTheory_RgUd_TP_Nil_Orb_Mod_mem_C_iff__116625459da9 (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (y : Matrix (Fin n) (Fin n) k) :
    y ∈ (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))).toSubmodule ↔ y ∈ Bz Z := by sorry

alias «PositivityTheory».«RgUd».«TP».«Nil».«Orb».«Mod».«mem_C_iff'» := P2M_PositivityTheory_RgUd_TP_Nil_Orb_Mod_mem_C_iff__116625459da9
