-- Prove2me | Theorems.hex_e2.hex_76.Thm_Formalism_MainNotions_LeviCoordinates_local_transport_of_position_change
-- name    : Formalism.MainNotions.LeviCoordinates.local_transport_of_position_change
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:21:16.561459+00:00
-- url     : https://prove2.me/theorems/e276c85f-1d88-51a5-9a54-734fb676e78d
-- title:
--   Levi Coordinates: local transport of position change
-- statement:
--   The Levi Coordinates construction uses the local transport of position change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/OrderedAtRanksOfPositionChange.lean#L190-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/OrderedAtRanksOfPositionChange.lean#L190-L199

import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.MainNotions.LeviCoordinates.local_transport_of_position_change (hD : DiscreteSeriesUniqueUpToUnitaryEquiv) (hC : HighestWeightUnique) (hP : PositionChange) : LocalTransport := by sorry
