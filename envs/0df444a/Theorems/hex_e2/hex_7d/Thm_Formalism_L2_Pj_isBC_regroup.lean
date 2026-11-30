-- Prove2me | Theorems.hex_e2.hex_7d.Thm_Formalism_L2_Pj_isBC_regroup
-- name    : Formalism.L2.Pj.isBC_regroup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:30:33.144141+00:00
-- url     : https://prove2.me/theorems/e27dc7bc-8d33-5e45-959b-0ad83f156cb4
-- title:
--   Pj: is BC regroup
-- statement:
--   The Pj construction uses the is BC regroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SpMapAlgHomId.lean#L215-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SpMapAlgHomId.lean#L215-L229

import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F) {r : ℕ}

theorem Formalism.L2.Pj.isBC_regroup [Algebra c.F c'.F] (halg : algebraMap c.F c'.F = incF c c' hle) {m d : ℕ}
    {f' : Rul Xo c'} {as : Fin m → c'.F} {gs : Fin m → Rul Xo c} (hBC : IsBC hle f' as gs)
    (B : Module.Basis (Fin d) c.F c'.F) :
    IsBC hle f' (fun j => B j) (fun j => ∑ i, (B.repr (as i) j) • gs i) := by sorry
