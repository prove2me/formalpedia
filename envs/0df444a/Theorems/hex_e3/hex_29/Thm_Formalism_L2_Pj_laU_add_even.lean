-- Prove2me | Theorems.hex_e3.hex_29.Thm_Formalism_L2_Pj_laU_add_even
-- name    : Formalism.L2.Pj.laU_add_even
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:30:29.253955+00:00
-- url     : https://prove2.me/theorems/e3293606-aad4-5526-9dae-fa89e52ed028
-- title:
--   Pj: la U add even
-- statement:
--   The Pj construction uses the la U add even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ChiProofs.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ChiProofs.lean#L57-L65

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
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
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
variable (U : Unf Xo c σ r)

theorem Formalism.L2.Pj.laU_add_even (a b : (E →+* ℂ) × ℕ → ℕ) (n m : ℕ) (hn : Even n) (hm : Even m) (k : U.Comp) :
    laU U (a + b) (n + m) k = laU U a n k + laU U b m k := by sorry
