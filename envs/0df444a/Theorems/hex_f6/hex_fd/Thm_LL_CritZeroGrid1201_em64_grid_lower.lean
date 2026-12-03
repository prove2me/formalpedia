-- Prove2me | Theorems.hex_f6.hex_fd.Thm_LL_CritZeroGrid1201_em64_grid_lower
-- name    : LL_CritZeroGrid1201.em64_grid_lower
-- status  : Open
-- author  : @dErrelict
-- created : 2026-12-03T00:41:54.351206+00:00
-- url     : https://prove2.me/theorems/f6fd1285-896f-5786-9386-3359999cee4b
-- title:
--   Finite Euler–Maclaurin sum on the modulus 13 lower grid
-- statement:
--   At each of the 92 lower-grid points and for each primitive character modulo 13, the 64-term Euler–Maclaurin approximation has modulus at least 11/1000.
-- source:
--   https://prove2.me/theorems/dcdafa87-6b2a-50e2-a12d-4b6f18ade464 and https://prove2.me/theorems/efec3c91-2351-5be1-b423-5065b7a5bc08

import Definitions.hex_9a.hex_46.Def_LL_CritZeroGrid1201_EMApprox

namespace LL_CritZeroGrid1201

theorem em64_grid_lower (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive) (k : ℕ) (hk : k < 92) :
    11 / 1000 ≤ ‖gridEM χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖ := by sorry

end LL_CritZeroGrid1201
