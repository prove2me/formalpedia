-- Prove2me | Theorems.hex_fc.hex_46.Thm_P2M_GlobalTheory_ShFam_spMap_inj__2a3f4de9823f
-- name    : P2M_GlobalTheory_ShFam_spMap_inj__2a3f4de9823f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:51:23.989016+00:00
-- url     : https://prove2.me/theorems/fc4691b2-ce23-5214-8798-ec7ac4264591
-- title:
--   P2 M Global Theory Sh Fam sp Map inj  2a3f4de9823f: P2 M Global Theory Sh Fam sp Map inj  2a3f4de9823f
-- statement:
--   The P2 M Global Theory Sh Fam sp Map inj  2a3f4de9823f construction uses the P2 M Global Theory Sh Fam sp Map inj  2a3f4de9823f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenFrameBasePointLiftsUniqueFlagSpace.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenFrameBasePointLiftsUniqueFlagSpace.lean#L22-L24

import Mathlib
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriIff
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_28.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriesFlagsIffAdaptedFrameAtImageStatement
import Definitions.hex_74.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieEigenspaceFrameCoordinatesUniqueInvertibleStatement
import Definitions.hex_84.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieEigenspaceFrameCoordinatesCompStatement
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieEigenspaceFrameStableOfIsLocalRingStatement
import Definitions.hex_67.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenFrameBasePointLiftsUniqueFlagSpace
import Theorems.hex_5c.hex_6e.Thm_P2M_GlobalTheory_LevCover_spMap_inj__60b6352f6bfd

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
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.FlagBundle
open GlobalTheory GlobalTheory.ShFam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F]

theorem P2M_GlobalTheory_ShFam_spMap_inj__2a3f4de9823f {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spMap f = spMap g) : f = g := by sorry

alias «GlobalTheory».«ShFam».«spMap_inj'» := P2M_GlobalTheory_ShFam_spMap_inj__2a3f4de9823f
