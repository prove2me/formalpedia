-- Prove2me | Theorems.hex_f2.hex_20.Thm_P2M_Formalism_MainNotions_BridgeLemma__corank_one_pair_count_733aec08f042
-- name    : P2M_Formalism_MainNotions_BridgeLemma__corank_one_pair_count_733aec08f042
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:10:34.923026+00:00
-- url     : https://prove2.me/theorems/f220edd4-da7e-5bcf-bbef-2a50f5fddafd
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  corank one pair count 733aec08f042: P2 M Formalism Main Notions Bridge Lemma  corank one pair count 733aec08f042
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  corank one pair count 733aec08f042 construction uses the P2 M Formalism Main Notions Bridge Lemma  corank one pair count 733aec08f042 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneD.lean#L35-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneD.lean#L35-L52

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

theorem P2M_Formalism_MainNotions_BridgeLemma__corank_one_pair_count_733aec08f042 (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q)
    (hSW : UnitaryVolumeMass.stSW D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c) (hC4 : UnitaryVolumeMass.PartnerCountBound D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c)
    (hF : rowsSingleFibre X Y) (hF' : wordPairTermSingleFibre X Y) (x y : GramM D) (hx : wordPairGramGood X u u' large₂ c x)
    (hy : wordPairGramGood X u u' large₂ c y) (S' : Finset (D.s.Pair u u'))
    (hS' : ∀ p ∈ S', clsOne p ∧ D.s.relevant (D.s.pfst p) ∧ D.s.relevant (D.s.psnd p) ∧
      ZEquiv (termGramMatrix X (D.s.pfst p)) x ∧ ZEquiv (termGramMatrix X (D.s.psnd p)) y) :
    ∑ p ∈ S', X.wRow p ≤ massRows D Y.F0 Y.what₂ * twoLabelCount D large₂ u u' c x y := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«corank_one_pair_count» := P2M_Formalism_MainNotions_BridgeLemma__corank_one_pair_count_733aec08f042
