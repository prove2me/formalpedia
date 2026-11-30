-- Prove2me | Theorems.hex_df.hex_8e.Thm_Formalism_ZeroFreeDirichlet_noZeroComplex
-- name    : Formalism.ZeroFreeDirichlet.noZeroComplex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T10:42:44.456049+00:00
-- url     : https://prove2.me/theorems/df8e1c8d-c48c-4738-8708-61a1807523c6
-- title:
--   Zero Free Dirichlet: no Zero Complex
-- statement:
--   The Zero Free Dirichlet construction uses the no Zero Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/NoZeroComplex.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/NoZeroComplex.lean#L20-L21

import Definitions.hex_e5.hex_c7.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_LocalZeroExpansionWithMultiplicity
import Definitions.hex_8d.hex_80.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_LGrowth
import Definitions.hex_dc.hex_75.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_LRight
import Definitions.hex_3a.hex_ed.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_Positivity
import Definitions.hex_72.hex_a0.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_TrivLogDeriv
import Definitions.hex_6d.hex_2c.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_TrivReal
import Definitions.hex_67.hex_3a.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_LocalZerosOf
import Definitions.hex_f9.hex_62.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_NoZeroComplexOf
import Definitions.hex_8a.hex_f9.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_RealLargeTOf
import Definitions.hex_1d.hex_08.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_RealSmallTOf
import Definitions.hex_53.hex_ca.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_TwoRealOf
import Definitions.hex_82.hex_dd.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_ZFRDirichletOf
import Definitions.hex_a7.hex_8e.Def_Formalism_ZeroFreeRegion_FinalZFR
import Definitions.hex_b7.hex_9a.Def_Formalism_LandauZeroFreeBounds_NoZeroComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ZeroFreeDirichlet

theorem Formalism.ZeroFreeDirichlet.noZeroComplex : NoZeroComplex := by sorry
