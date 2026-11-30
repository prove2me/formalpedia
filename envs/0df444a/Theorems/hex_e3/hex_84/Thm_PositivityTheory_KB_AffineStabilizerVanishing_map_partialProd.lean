-- Prove2me | Theorems.hex_e3.hex_84.Thm_PositivityTheory_KB_AffineStabilizerVanishing_map_partialProd
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.map_partialProd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:56.499045+00:00
-- url     : https://prove2.me/theorems/e38412ca-e1e1-5154-9dbc-08dbeed40bff
-- title:
--   Affine Stabilizer Vanishing: map partial Prod
-- statement:
--   The Affine Stabilizer Vanishing construction uses the map partial Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/MapPartialProd.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/MapPartialProd.lean#L13-L17

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_43.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_MapPartialProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {G H K Y : Type} [Group G] [Group H] [Group K] [MulAction H Y]

theorem PositivityTheory.KB.AffineStabilizerVanishing.map_partialProd {M M' : Type} [Monoid M] [Monoid M'] (f : M →* M') {m : ℕ} (g : Fin m → M)
    (j : Fin (m + 1)) : f (Fin.partialProd g j) = Fin.partialProd (fun i => f (g i)) j := by sorry
