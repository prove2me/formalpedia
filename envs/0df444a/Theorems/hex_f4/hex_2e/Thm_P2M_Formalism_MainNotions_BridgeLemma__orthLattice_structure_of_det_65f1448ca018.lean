-- Prove2me | Theorems.hex_f4.hex_2e.Thm_P2M_Formalism_MainNotions_BridgeLemma__orthLattice_structure_of_det_65f1448ca018
-- name    : P2M_Formalism_MainNotions_BridgeLemma__orthLattice_structure_of_det_65f1448ca018
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:00:09.090904+00:00
-- url     : https://prove2.me/theorems/f42e4b8a-ff1a-56c7-889a-a45d8ebe1e35
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  orth Lattice structure of det 65f1448ca018: P2 M Formalism Main Notions Bridge Lemma  orth Lattice structure of det 65f1448ca018
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  orth Lattice structure of det 65f1448ca018 construction uses the P2 M Formalism Main Notions Bridge Lemma  orth Lattice structure of det 65f1448ca018 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeStructureOfDet.lean#L104-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeStructureOfDet.lean#L104-L111

import Definitions.hex_c3.hex_7e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_InnerMemOneOfMemDualOrthLattice
import Definitions.hex_0a.hex_e8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeStructureOfDet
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__orthLattice_structure_of_det_65f1448ca018 (D : D7) (u : D.what₂.Word)
    (hdet : ForPrimeFlagLattice D u fun F0 Λ =>
      latDetH (D.sp.X 0).hT (L0X D Λ (lf D F0)) = ((Tu D u ^ D.R.f : ℕ) : ℝ)) : BaseLatticeStructure D u := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«orthLattice_structure_of_det» := P2M_Formalism_MainNotions_BridgeLemma__orthLattice_structure_of_det_65f1448ca018
