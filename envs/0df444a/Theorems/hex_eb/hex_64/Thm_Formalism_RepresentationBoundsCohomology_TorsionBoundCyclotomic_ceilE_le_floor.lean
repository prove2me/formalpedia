-- Prove2me | Theorems.hex_eb.hex_64.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_ceilE_le_floor
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.ceilE_le_floor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:57:54.044796+00:00
-- url     : https://prove2.me/theorems/eb643ecd-27e3-4837-a618-b98bf93e83a0
-- title:
--   Torsion Bound Cyclotomic: ceil E le floor
-- statement:
--   The Torsion Bound Cyclotomic construction uses the ceil E le floor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MinimalExponentAttained.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MinimalExponentAttained.lean#L34-L45

import Definitions.hex_36.hex_d0.Def_Formalism_WachLatticeTwists_HodgeTateChains_Statement
import Definitions.hex_77.hex_19.Def_Formalism_WindowSums_AnnihilatorPolynomials_ValProd
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.ceilE_le_floor (d e : ℕ) : ceilE (d + 2) e ≤ e / (d + 2 - 1) + 1 := by sorry
