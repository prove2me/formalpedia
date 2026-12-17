-- Prove2me | Theorems.hex_ef.hex_da.Thm_GlobalTheory_ShFam_FlagTie_mem_O_generic
-- name    : GlobalTheory.ShFam.FlagTie.mem_O_generic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:49:25.773478+00:00
-- url     : https://prove2.me/theorems/efdad80a-5840-5bc2-ad8d-ac62e3a7e5bf
-- title:
--   Flag Tie: mem O generic
-- statement:
--   The Flag Tie construction uses the mem O generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFullFlagFamilyLieCompatibleGraded.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFullFlagFamilyLieCompatibleGraded.lean#L60-L63

import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFullFlagFamilyLieCompatibleGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.FlagTie
variable {F : Type} [Field F] {ι : Type} [Finite ι] {m : ι → ℕ}

theorem GlobalTheory.ShFam.FlagTie.mem_O_generic (Y : Var F) (x : Y.Fn) : x ∈ ((ratOf Y).O (genericPoint Y.X)).toSubring := by sorry
