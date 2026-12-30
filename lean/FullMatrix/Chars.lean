/-! ASCII rows of the full adjacency matrix. Column zero is the low bit of w. -/
namespace CappedFullMatrix

def digit (b : Bool) : Char := cond b '1' '0'

def emitRow : Nat → Nat → List Char
  | 0, _ => ['\n']
  | k+1, w => digit ((w % 2).beq 1) :: emitRow k (w >>> 1)

def matrixText (n : Nat) (rows : List Nat) : String :=
  String.ofList (rows.flatMap (emitRow n))

end CappedFullMatrix
