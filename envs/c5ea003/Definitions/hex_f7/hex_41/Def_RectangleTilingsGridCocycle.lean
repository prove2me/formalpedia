-- Prove2me | Definitions.hex_f7.hex_41.Def_RectangleTilingsGridCocycle
-- name    : RectangleTilingsGridCocycle
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:04:44.805459+00:00
-- url     : https://prove2.me/theorems/f74172a2-10fb-5759-845f-0a92b1eec2c2
-- title:
--   RectangleTilingsGridCocycle

import Mathlib.Tactic.Group
import Mathlib.Data.Int.Init
import Init

set_option autoImplicit false

namespace ContinuousRectangleTilings

variable {G : Type*} [Group G]

 def lineProduct (edge : ℤ → G) (n : ℤ) : G :=
  n.inductionOn' 0 1
    (fun k _ acc => acc * edge k)
    (fun k _ acc => acc * (edge (k - 1))⁻¹)

@[simp]  theorem lineProduct_zero (edge : ℤ → G) : lineProduct edge 0 = 1 :=
  Int.inductionOn'_self





/-- A group-valued connection on the oriented unit edges of the square lattice.
    The two increasing paths around every unit square have equal products. -/
@[ext] structure FlatGridEdges (G : Type*) [Group G] where
  horizontal : ℤ → ℤ → G
  vertical : ℤ → ℤ → G
  square (i j : ℤ) :
    horizontal i j * vertical (i + 1) j = vertical i j * horizontal i (j + 1)

namespace FlatGridEdges

variable (E : FlatGridEdges G)



/-- Integrate the connection along the vertical axis and then horizontally. -/
def potential (i j : ℤ) : G :=
  lineProduct (E.vertical 0) j * lineProduct (fun k => E.horizontal k j) i

@[simp] theorem potential_zero : E.potential 0 0 = 1 := by
  simp [potential]







/-- View the same connection from a translated origin. -/
def translated (a b : ℤ) : FlatGridEdges G where
  horizontal i j := E.horizontal (a + i) (b + j)
  vertical i j := E.vertical (a + i) (b + j)
  square i j := by simpa [add_assoc] using E.square (a + i) (b + j)



/-- Apply a group homomorphism to all edge labels. -/
def map {H : Type*} [Group H] (f : G →* H) : FlatGridEdges H where
  horizontal i j := f (E.horizontal i j)
  vertical i j := f (E.vertical i j)
  square i j := by simpa only [map_mul] using congrArg f (E.square i j)





end FlatGridEdges

end ContinuousRectangleTilings


