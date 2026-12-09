-- Prove2me | Theorems.hex_f9.hex_5d.Thm_P2M_GlobalTheory_ShFam_FlagCheck_mono_gen__1f27d73eb23c
-- name    : P2M_GlobalTheory_ShFam_FlagCheck_mono_gen__1f27d73eb23c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:39:17.033061+00:00
-- url     : https://prove2.me/theorems/f95d7abb-1757-500c-b6d1-66a234c42432
-- title:
--   P2 M Global Theory Sh Fam Flag Check mono gen  1f27d73eb23c: P2 M Global Theory Sh Fam Flag Check mono gen  1f27d73eb23c
-- statement:
--   The P2 M Global Theory Sh Fam Flag Check mono gen  1f27d73eb23c construction uses the P2 M Global Theory Sh Fam Flag Check mono gen  1f27d73eb23c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotRedDouble.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotRedDouble.lean#L30-L35

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_a2.hex_60.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotRedDouble
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.FlagCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {F : Type} [Field F] {Z : Model Xo c β} {e : F ≃+* c.F}

theorem P2M_GlobalTheory_ShFam_FlagCheck_mono_gen__1f27d73eb23c (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) : Mono (genι Y) := by sorry

alias «GlobalTheory».«ShFam».«FlagCheck».«mono_genι» := P2M_GlobalTheory_ShFam_FlagCheck_mono_gen__1f27d73eb23c
