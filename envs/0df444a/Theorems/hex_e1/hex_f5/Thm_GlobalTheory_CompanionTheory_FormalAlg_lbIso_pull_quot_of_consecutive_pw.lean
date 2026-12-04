-- Prove2me | Theorems.hex_e1.hex_f5.Thm_GlobalTheory_CompanionTheory_FormalAlg_lbIso_pull_quot_of_consecutive_pw
-- name    : GlobalTheory.CompanionTheory.FormalAlg.lbIso_pull_quot_of_consecutive_pw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:50:21.697764+00:00
-- url     : https://prove2.me/theorems/e1f546e7-e920-5c86-86b8-feec5bb6a6e8
-- title:
--   Formal Alg: lb Iso pull quot of consecutive pw
-- statement:
--   The Formal Alg construction uses the lb Iso pull quot of consecutive pw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullbackTwistIsoDifference.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullbackTwistIsoDifference.lean#L12-L28

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_42.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLineBundleOfThickenings
import Definitions.hex_0d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffOfSec
import Definitions.hex_6a.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackTwistIsoDifference
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg

theorem GlobalTheory.CompanionTheory.FormalAlg.lbIso_pull_quot_of_consecutive_pw : ∀ {X Y : Scheme.{0}} (b : Y ⟶ X) (A C : LB X) (N : LB Y) (n : ℤ), A.IsLB → C.IsLB → N.IsLB → LBIso (A.pull b) (pw N n) → LBIso (C.pull b) (pw N (n + 1)) → LBIso N ((tw C A (-1)).pull b) := by sorry
