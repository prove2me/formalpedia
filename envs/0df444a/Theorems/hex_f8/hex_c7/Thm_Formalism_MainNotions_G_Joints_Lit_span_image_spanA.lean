-- Prove2me | Theorems.hex_f8.hex_c7.Thm_Formalism_MainNotions_G_Joints_Lit_span_image_spanA
-- name    : Formalism.MainNotions.G.Joints.Lit.span_image_spanA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:32:45.85149+00:00
-- url     : https://prove2.me/theorems/f8c7f4ad-e499-5b6c-ab6e-889572f90226
-- title:
--   Lit: span image span A
-- statement:
--   The Lit construction uses the span image span A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/JointsLit.lean#L197-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/JointsLit.lean#L197-L217

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange
import Definitions.hex_b1.hex_ce.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_FinalP
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Formalism.MainNotions.G
open Formalism.BasicNotions Formalism.MainNotions.G IsDedekindDomain NumberField Formalism.MainNotions.G.LatticeSystems
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.Lit
variable {D : D7}

theorem Formalism.MainNotions.G.Joints.Lit.span_image_spanA (c : LatCmp D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    [IsFractionRing (D.gat u w hg).O (D.gat u w hg).Kf] (T : Set ((D.fm u).lat 0).V) :
    Submodule.span (D.gat u w hg).O (c.cmp u w hg '' (Submodule.span (𝓞 D.what₂.LL) T : Set ((D.fm u).lat 0).V)) =
      Submodule.span (D.gat u w hg).O (c.cmp u w hg '' T) := by sorry
