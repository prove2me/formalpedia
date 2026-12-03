-- Prove2me | Theorems.hex_fd.hex_71.Thm_Formalism_L2_G_ServJoint_lvlE_lvlPr_V0E
-- name    : Formalism.L2.G.ServJoint.lvlE_lvlPr_V0E
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:33:51.039047+00:00
-- url     : https://prove2.me/theorems/fd71d680-a3c7-54cf-a37c-b9e8572521b3
-- title:
--   Serv Joint: lvl E lvl Pr V0 E
-- statement:
--   The Serv Joint construction uses the lvl E lvl Pr V0 E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/LevelOperatorFixesImage.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/LevelOperatorFixesImage.lean#L22-L29

import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_83.hex_8c.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_LevelOperatorFixesImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
open scoped ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K) {G : Type} [Group G] [Fintype G]
  (r : Representation K G S.Forms) (X : Finset (G → K)) (P : Subgroup G) (ψ : P →* Kˣ)

theorem Formalism.L2.G.ServJoint.lvlE_lvlPr_V0E {v0 : InfinitePlace K} (h0 : IsConjAt v0) (hpos : (S.H.map v0.embedding).PosDef) (hr : S.ActGood r)
    (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (F : Fin (S.BaseDimension r X P ψ) → K) :
    (S.lvlE r P ψ).mulVec ((S.lvlPr r P ψ * S.V0E r X P ψ).mulVec F) = (S.V0E r X P ψ).mulVec F := by sorry
