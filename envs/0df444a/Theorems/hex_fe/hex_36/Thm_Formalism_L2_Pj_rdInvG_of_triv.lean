-- Prove2me | Theorems.hex_fe.hex_36.Thm_Formalism_L2_Pj_rdInvG_of_triv
-- name    : Formalism.L2.Pj.rdInvG_of_triv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:45:11.376169+00:00
-- url     : https://prove2.me/theorems/fe367ce2-3f34-58d8-b269-761a56ba0f88
-- title:
--   Pj: rd Inv G of triv
-- statement:
--   The Pj construction uses the rd Inv G of triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ReadLeaves.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ReadLeaves.lean#L35-L37

import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
import Definitions.hex_7b.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}

theorem Formalism.L2.Pj.rdInvG_of_triv (U : Unf Xo c σ r) (hU : IsUnf U) (hχ : ∀ k la γ, (U.X k).χ la γ = 1) : RdInvG U := by sorry
