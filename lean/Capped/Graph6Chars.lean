/-! Packed representation of graph6 payloads, with six low-order
bits per character. The lookup table reverses each group of six bits. -/

namespace CappedGraph6

def reverse6 (x : Nat) : Nat :=
  (39091660068610740195289358091874721780611899854937703524990310279341814595444802519651805172044614241588405025703936 >>> (6*x)) % 64

def emitBlock : Nat → Nat → List Char
  | 0, _ => []
  | k+1, w => Char.ofNat (63 + reverse6 (w % 64)) :: emitBlock k (w >>> 6)

def emit (words : List (Nat × Nat)) : List Char :=
  words.flatMap fun p => emitBlock p.1 p.2

def header (n : Nat) : List Char :=
  ['~', Char.ofNat (63 + n / 4096), Char.ofNat (63 + n / 64 % 64), Char.ofNat (63 + n % 64)]

def whole (n : Nat) (ws : List (Nat × Nat)) : String :=
  String.ofList (header n ++ emit ws ++ ['\n'])

end CappedGraph6
