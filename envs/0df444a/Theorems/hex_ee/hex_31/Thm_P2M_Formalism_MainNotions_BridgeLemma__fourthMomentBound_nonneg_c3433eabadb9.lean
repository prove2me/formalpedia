-- Prove2me | Theorems.hex_ee.hex_31.Thm_P2M_Formalism_MainNotions_BridgeLemma__fourthMomentBound_nonneg_c3433eabadb9
-- name    : P2M_Formalism_MainNotions_BridgeLemma__fourthMomentBound_nonneg_c3433eabadb9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:27:25.451228+00:00
-- url     : https://prove2.me/theorems/ee314a7c-adad-52e6-b45b-849b83569117
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  fourth Moment Bound nonneg c3433eabadb9: P2 M Formalism Main Notions Bridge Lemma  fourth Moment Bound nonneg c3433eabadb9
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  fourth Moment Bound nonneg c3433eabadb9 construction uses the P2 M Formalism Main Notions Bridge Lemma  fourth Moment Bound nonneg c3433eabadb9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneD.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneD.lean#L29-L33

import Definitions.hex_1d.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneC
import Definitions.hex_a0.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}

theorem P2M_Formalism_MainNotions_BridgeLemma__fourthMomentBound_nonneg_c3433eabadb9 (D : D7) (large₂ : SizeData₂ D) (hc : 0 ≤ c) (x y : GramM D) : 0 ≤ gramPairQuadrupleBound D large₂ c x y := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«fourthMomentBound_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__fourthMomentBound_nonneg_c3433eabadb9
