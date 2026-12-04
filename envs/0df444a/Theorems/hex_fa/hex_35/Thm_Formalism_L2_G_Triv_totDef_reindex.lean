-- Prove2me | Theorems.hex_fa.hex_35.Thm_Formalism_L2_G_Triv_totDef_reindex
-- name    : Formalism.L2.G.Triv.totDef_reindex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:19:47.730789+00:00
-- url     : https://prove2.me/theorems/fa357671-9b78-5053-b739-2970b31a09be
-- title:
--   Triv: tot Def reindex
-- statement:
--   The Triv construction uses the tot Def reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TrivialTransfer/GramTotallyDefinite.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TrivialTransfer/GramTotallyDefinite.lean#L28-L42

import Definitions.hex_3c.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsStab
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_ed.hex_ce.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GenCoprime
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Triv
open Formalism.L2.G.Cmp
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n m : Type} [Fintype n] [Fintype m]
  [DecidableEq n] [DecidableEq m]
omit [DecidableEq n] [DecidableEq m]

theorem Formalism.L2.G.Triv.totDef_reindex (e : n ≃ m) (σ : E →ₐ[F] E) (J : Matrix n n E) (h : IsTotDef σ J) : IsTotDef σ (J.reindex e e) := by sorry
