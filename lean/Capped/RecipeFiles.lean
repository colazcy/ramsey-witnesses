import Capped.Recipes

/-!
# Text of the five construction recipes

Render the mathematical base adjacency and the ordered centres, together
with the parameters used by the construction. The source digest is printed
as provenance metadata. Its comparison with the old graph6 bytes is a
separate reproducibility check in tools/check_graphs.py.
-/
namespace CappedRecipeFiles
open CappedSemantic CappedRecipes

private def decimal (x : Nat) : List Char := (toString x).toList

private def lines (xs : List (List Char)) : List Char :=
  (xs.intersperse [',', '\n']).flatten

private def baseLine (r : Recipe) (u : Nat) : List Char :=
  "    \"".toList ++ (List.range r.b).map
    (fun v => cond (baseAdj r u v) '1' '0') ++ ['"']

/-- The layout used by the archived files, including the last LF. -/
def render (r : Recipe) (edges : Nat) (sourceDigest : String) : String :=
  String.ofList (
    "{\n  \"base\": [\n".toList ++
    lines ((List.range r.b).map (baseLine r)) ++
    "\n  ],\n  \"source_file\": \"graphs/R8_".toList ++ decimal r.t ++
    "_n".toList ++ decimal (21 * r.b) ++ ".g6\",\n  \"source_sha256\": \"".toList ++
    sourceDigest.toList ++ "\",\n  \"s\": 8,\n  \"t\": ".toList ++ decimal r.t ++
    ",\n  \"centres\": [\n".toList ++
    lines (r.centres.map (fun u => "    ".toList ++ decimal u)) ++
    "\n  ],\n  \"old_order\": ".toList ++ decimal (21 * r.b) ++
    ",\n  \"order\": ".toList ++ decimal (n r) ++
    ",\n  \"edges\": ".toList ++ decimal edges ++ "\n}\n".toList)

set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

def file16 : String := include_str "../graphs/r8_16/recipe.json"
def digest16 := "fdb78d6fddad5fb7af58bf47d8b2bad3d812ac4c26c07732d1fb3db2d11e4595"

theorem r8_16_recipe : render r8_16 191357 digest16 = file16 := by
  decide +kernel

def file17 : String := include_str "../graphs/r8_17/recipe.json"
def digest17 := "4f4cce1a56ef77d9a7ad74bb32b19d01a5bbaf39959959d4fc8f0f80ecd1c502"

theorem r8_17_recipe : render r8_17 243626 digest17 = file17 := by
  decide +kernel

def file18 : String := include_str "../graphs/r8_18/recipe.json"
def digest18 := "4741ed4a8aa93655bb144403347868403dc48c374583af754009cfab606408aa"

theorem r8_18_recipe : render r8_18 313893 digest18 = file18 := by
  decide +kernel

def file20 : String := include_str "../graphs/r8_20/recipe.json"
def digest20 := "5d7733f9e59563d4c0927eb69795425b76f097d4c32b7479437758343e6ec099"

theorem r8_20_recipe : render r8_20 452599 digest20 = file20 := by
  decide +kernel

def file21 : String := include_str "../graphs/r8_21/recipe.json"
def digest21 := "1df71d9b0c35354012ec5849a14b6c106457ab349f90d9da00b5a6deec4fbf85"

theorem r8_21_recipe : render r8_21 545650 digest21 = file21 := by
  decide +kernel

end CappedRecipeFiles
