-- Prove2me | Theorems.hex_eb.hex_c9.Thm_GlobalTheory_ChernReg_exists_isExph
-- name    : GlobalTheory.ChernReg.exists_isExph
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:53:57.239423+00:00
-- url     : https://prove2.me/theorems/ebc9f241-3667-5ab5-a5de-12874aace28b
-- title:
--   Chern Reg: exists is Exph
-- statement:
--   The Chern Reg construction uses the exists is Exph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsExph.lean#L20-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsExph.lean#L20-L55

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Definitions.hex_84.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOn
import Definitions.hex_9d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOnUnion
import Definitions.hex_9a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOfIsExphOnUniv
import Definitions.hex_fd.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChernReg
open Set

theorem GlobalTheory.ChernReg.exists_isExph : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (σ : F →+* ℂ) (a : ChartForm Y.str σ Y.dim),
    IsKaehlerForm (Y.an σ) a → ∃ E : ChartMap Y.str σ Y.dim, IsExph a E := by sorry
