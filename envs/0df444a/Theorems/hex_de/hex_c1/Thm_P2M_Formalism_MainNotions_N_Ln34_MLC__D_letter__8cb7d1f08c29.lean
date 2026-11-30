-- Prove2me | Theorems.hex_de.hex_c1.Thm_P2M_Formalism_MainNotions_N_Ln34_MLC__D_letter__8cb7d1f08c29
-- name    : P2M_Formalism_MainNotions_N_Ln34_MLC__D_letter__8cb7d1f08c29
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:50.116808+00:00
-- url     : https://prove2.me/theorems/dec14cb1-466a-539d-8ec8-bbce864e8fc8
-- title:
--   P2 M Formalism Main Notions N Ln34 MLC  D letter  8cb7d1f08c29: P2 M Formalism Main Notions N Ln34 MLC  D letter  8cb7d1f08c29
-- statement:
--   The P2 M Formalism Main Notions N Ln34 MLC  D letter  8cb7d1f08c29 construction uses the P2 M Formalism Main Notions N Ln34 MLC  D letter  8cb7d1f08c29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfC.lean#L45-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfC.lean#L45-L58

import Definitions.hex_6b.hex_ba.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfB
import Definitions.hex_5c.hex_5c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MLC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem P2M_Formalism_MainNotions_N_Ln34_MLC__D_letter__8cb7d1f08c29 {i : ZMod n} {x : W.DD T} (hx : (letE (O := O) i : LetA O n) • x = x) :
    (letE (O := O) (i + 1) : LetA O n) • W.φD T x = W.φD T x := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«MLC».«φD_letter'» := P2M_Formalism_MainNotions_N_Ln34_MLC__D_letter__8cb7d1f08c29
