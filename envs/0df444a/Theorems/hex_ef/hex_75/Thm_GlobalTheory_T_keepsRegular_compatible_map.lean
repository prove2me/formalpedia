-- Prove2me | Theorems.hex_ef.hex_75.Thm_GlobalTheory_T_keepsRegular_compatible_map
-- name    : GlobalTheory.T.keepsRegular_compatible_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:24:52.337655+00:00
-- url     : https://prove2.me/theorems/ef75b71d-23af-58a3-8746-2e4cbfdedda2
-- title:
--   T: keeps Regular compatible map
-- statement:
--   The T construction uses the keeps Regular compatible map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KeepsRegularCompatibleMapStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KeepsRegularCompatibleMapStatement.lean#L9-L10

import Mathlib
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KeepsRegularCompatibleMap
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_be.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KeepsRegularCompatibleMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.keepsRegular_compatible_map : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (X Z : GMod Xo c) (π : Z.X ⟶ X.X) (DX : GlobalTheory.EffCartierData X.X), Z.j ≫ π = X.j → DX.KeepsRegular π := by sorry
