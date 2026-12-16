-- Prove2me | Theorems.hex_f6.hex_37.Thm_P2M_GlobalTheory_FlagCptBase_isClosed_range___426c8abf5914
-- name    : P2M_GlobalTheory_FlagCptBase_isClosed_range___426c8abf5914
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:16:13.284473+00:00
-- url     : https://prove2.me/theorems/f6371776-4a64-506a-bdc0-c2e104d85a2b
-- title:
--   P2 M Global Theory Flag Cpt Base is Closed range   426c8abf5914: P2 M Global Theory Flag Cpt Base is Closed range   426c8abf5914
-- statement:
--   The P2 M Global Theory Flag Cpt Base is Closed range   426c8abf5914 construction uses the P2 M Global Theory Flag Cpt Base is Closed range   426c8abf5914 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFlagComponentPointOverGeometricBasePoint.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFlagComponentPointOverGeometricBasePoint.lean#L27-L33

import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_42.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagComponentPointOverGeometricBasePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCptBase
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] {e : F ≃+* c.F}

theorem P2M_GlobalTheory_FlagCptBase_isClosed_range___426c8abf5914 (C : FlagCpt Z e) : IsClosed (Set.range C.π) := by sorry

alias «GlobalTheory».«FlagCptBase».«isClosed_range_π» := P2M_GlobalTheory_FlagCptBase_isClosed_range___426c8abf5914
