-- Prove2me | Theorems.hex_dd.hex_97.Thm_Formalism_L2_Pj_rd_homog
-- name    : Formalism.L2.Pj.rd_homog
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:25:31.394137+00:00
-- url     : https://prove2.me/theorems/dd972d58-a718-5bf5-8a72-58d840255b5f
-- title:
--   Pj: rd homog
-- statement:
--   The Pj construction uses the rd homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ZeroWeightAlgebraicPart.lean#L336-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ZeroWeightAlgebraicPart.lean#L336-L352

import Definitions.hex_a9.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieReadingOf
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_90.hex_9f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ZeroWeightAlgebraicPart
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7} {T : Top D}
variable (h : LawsP T) {j : ℕ} (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
  {κ : Comp (T.Q.Xo j) T.Q.c → (T.U j T.σ₀).Comp} (hκ : KappaTie j hG κ) (Z : Comp (T.Q.Xo j) T.Q.c)
  {x₀ : Frame ((T.U j T.σ₀).X (κ Z)).Ψ D.R.r} (hx0 : x₀ ∈ ((T.U j T.σ₀).X (κ Z)).dom)

theorem Formalism.L2.Pj.rd_homog {G : WTZ D.host.E} {f : AC Z} (hf : f ∈ RgR h hj hG Z) (hfA : f ∈ AG Z G) :
    ∃ g ∈ secZ T j G, rdRg h hj hG hκ Z hx0 ⟨f, hf⟩ = evFr h hj hx0 g ∧
      f = AddMonoidAlgebra.single G (evC hG Z g) := by sorry
