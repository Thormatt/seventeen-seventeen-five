module

public import Mathlib.Data.Nat.Bitwise

/-! # Finite certificate for the conductor-17 tangent calculation at 5
Coefficients in the basis 1,z,…,z¹⁵ occupy sixteen-bit limbs. Multiplication
is cyclic convolution with z¹⁷=1, followed by subtraction of the coefficient
of z¹⁶ in every slot, since 1+z+⋯+z¹⁶=0.
-/

@[expose] public section
namespace Proofs.Beal.SeventeenRamifiedTangent

def limb (x i : ℕ) := (x >>> (16*i)) % 65536
def pack (f : ℕ → ℕ) : ℕ :=
  (List.range 16).foldl (fun s i => s + (f i <<< (16*i))) 0

def reduce (q x : ℕ) : ℕ :=
  let top := limb x 16 + limb x 33
  pack fun i => (limb x i + limb x (i+17) + 65536*q - top) % q

def mul (x y : ℕ) := reduce 25 (x*y)
def add (x y : ℕ) := reduce 25 (x+y)
def sub (x y : ℕ) := add x (mul 24 y)
def power (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => mul (power x n) x

def z : ℕ := 65536
def t := add z (power z 16)
def permute (a x : ℕ) : ℕ := reduce 25 <|
  (List.range 16).foldl (fun s j => s + (limb x j <<< (16*((a*j)%17)))) 0
def beta : ℕ := 0x1000070017000e00050015000c00030013000a0001001100080018000f0014
def x₀ : ℕ := 0x1400140017000d000d0013000900090013000d000d00170014001400000013
def chars : Array ℕ := #[
  0x1000200010000000400030002000300040004000400040002,
  0x4000300040003000300020004000100030002000200010002000100000000,
  0x1000100030004000400010003000200040001000100020004000400000000,
  0x400000001000200020004000000020002000300040000000400040002,
  0x1000200020004000100010004000300010001000300000000000100020001,
  0x4000300030002000400010001000000000002000400030003000200010003,
  0x4000000040001000100000000000000000004000400010000000100000000,
  0x100010000000400020000000000030001000000040004000000000000,
  0x3000200010003000300000000000300030000000000020001000000030004,
  0x300000003000300010004000200000003000300010003000100010003,
  0x2000000010002000300020004000400010000000100020003000100030004,
  0x1000400000003000100040003000400030001000400020003000100020001,
  0x2000100010000000400020000000400020000000400030003000200040002,
  0x1000300040004000300040000000000010002000100010002000400000000,
  0x4000200020001000300040001000100030004000100000000000300020001,
  0x4000000000003000000030001000300010004000100040004000000040002]
def firstUnits : Array ℕ := #[
  0x1000200030004000000010002000300040000000100020003000400000000,
  0x2000100030002000400030000000400010000000200010003000200040002,
  0x1000000010002000100020003000200030004000300040000000400000000,
  0x1000200030001000200030004000200030004000000030004000000010003,
  0x2000200040004000100030003000000000002000400040001000100030004,
  0x3000100040002000300010004000200000003000400020000000300010003,
  0x30003000300010001000100010004000400040002000200020001,
  0x3000100040002000000030001000100040002000000030001000400020001]
def thirdUnits : Array ℕ := #[
  0x100040000000000000001000400000000000000010004000000000000,
  0x1000100010001000200010000000200010000000100010001000100020001,
  0x1000000010004000100040000000400000000000000000000,
  0x3000400040003000400040004000400040004000000040004000000030004,
  0x4000400000000000100000000000000000004000000000001000100000000,
  0x4000300040004000400030004000400000004000400040000000400030004,
  0x10001000100000000000000000004000400040000000000000000,
  0x1000000040000000000010000000000040000000000010000000400000000]
def localRows : List ℕ := [0, 3, 4, 2, 5, 6, 7, 8, 18, 19, 16, 20, 21, 22, 23, 24]
def localInverse : List (List ℕ) := [
  [2, 1, 0, 1, 4, 1, 2, 4, 2, 4, 2, 3, 4, 3, 3, 4],
  [0, 3, 2, 1, 2, 3, 0, 3, 1, 1, 2, 4, 4, 1, 4, 0],
  [2, 1, 0, 1, 0, 4, 1, 0, 1, 3, 4, 1, 0, 3, 1, 1],
  [0, 0, 4, 2, 0, 2, 4, 2, 3, 4, 4, 2, 4, 2, 0, 0],
  [1, 3, 1, 4, 1, 0, 2, 2, 0, 0, 3, 4, 0, 0, 2, 1],
  [3, 4, 0, 3, 0, 2, 3, 4, 1, 2, 0, 1, 3, 3, 1, 4],
  [3, 4, 2, 4, 2, 4, 4, 3, 4, 1, 3, 4, 1, 0, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 2, 0, 0, 4, 4, 4],
  [4, 3, 4, 1, 4, 1, 4, 3, 2, 1, 1, 2, 3, 0, 3, 1],
  [4, 4, 1, 2, 4, 1, 4, 3, 2, 3, 0, 3, 2, 2, 2, 3],
  [0, 0, 2, 1, 1, 2, 3, 3, 3, 2, 1, 3, 1, 3, 0, 2],
  [0, 0, 3, 4, 0, 4, 3, 4, 4, 3, 0, 2, 4, 3, 4, 2],
  [2, 1, 2, 3, 2, 0, 4, 4, 4, 4, 1, 0, 1, 0, 0, 2],
  [1, 3, 0, 1, 0, 4, 1, 3, 1, 2, 2, 3, 3, 3, 0, 0],
  [1, 3, 4, 3, 4, 3, 3, 1, 0, 0, 4, 1, 4, 0, 0, 4],
  [3, 4, 1, 2, 3, 2, 3, 4, 4, 1, 0, 2, 3, 4, 4, 4]]
def firstRows : List ℕ := [2, 1, 3, 5, 6, 8, 4, 7]
def firstInverse : List (List ℕ) := [
  [3, 4, 3, 3, 0, 0, 0, 3],
  [0, 0, 2, 0, 3, 0, 3, 2],
  [2, 0, 0, 0, 3, 2, 3, 0],
  [0, 0, 3, 2, 2, 3, 0, 0],
  [2, 3, 0, 0, 0, 3, 0, 2],
  [0, 3, 0, 2, 0, 3, 2, 0],
  [2, 3, 2, 0, 0, 0, 3, 0],
  [0, 4, 0, 3, 3, 0, 0, 3]]
def thirdRows : List ℕ := [3, 1, 5, 2, 4, 6, 7, 8]
def thirdInverse : List (List ℕ) := [
  [4, 3, 2, 2, 2, 1, 0, 2],
  [0, 2, 4, 4, 2, 4, 3, 2],
  [4, 3, 3, 3, 0, 2, 2, 1],
  [2, 0, 1, 3, 4, 0, 1, 2],
  [2, 1, 4, 1, 4, 2, 3, 2],
  [3, 4, 3, 1, 3, 4, 2, 0],
  [3, 0, 2, 0, 4, 3, 4, 1],
  [4, 4, 0, 3, 3, 2, 4, 4]]

def seeds : Array ℕ := #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17]
def weights : Array ℕ := #[2,2,4,4,3,0,3,2,1,0,1,0,1,2,4,0]

def parameter (j : ℕ) : ℕ :=
  let n := j-1
  add (mul (1+n/8) (power t (n%8))) (power t (n/8%8))

def logPair (T : ℕ) : ℕ × ℕ :=
  let T5 := power T 5
  (reduce 5 (sub (mul 17 (power T 3)) (mul (mul 13 x₀) T5)),
   reduce 5 (sub T (mul (power x₀ 2) T5)))

def testPoint (T C : ℕ) : Bool :=
  let T5 := power T 5
  let v := mul beta T5
  let S2 := add (power (add 1 (mul x₀ (power T 2))) 5) (power v 2)
  let S := add 1 (mul 13 (sub S2 1))
  let N := sub S v
  let D := add S v
  power S 2 == S2 && reduce 5 S == 1 && reduce 5 N != 0 && reduce 5 D != 0 &&
    mul (power (permute 7 N) 5) D ==
      mul (add 1 (mul 5 C)) (mul N (power (permute 7 D) 5))

def localColumns := seeds.map (fun j => logPair (parameter j))
def entry (p : ℕ × ℕ) (j : ℕ) := if j<16 then limb p.1 j else limb p.2 (j-16)

def inverseCheck (n : ℕ) (rows : List ℕ) (inv : List (List ℕ))
    (coeff : ℕ → ℕ → ℕ) : Bool :=
  let m := List.range n
  m.all fun i => m.all fun j =>
    (m.foldl (fun s k => s + inv[i]![k]! * coeff j rows[k]!) 0) % 5 == (if i=j then 1 else 0)

def checkUnit (j : ℕ) : Bool :=
  let r := power z (j+1)
  let d := sub 1 r
  let s := add 1 r
  reduce 5 d != 0 && reduce 5 (mul d firstUnits[j]!) == reduce 5 s &&
    reduce 5 (mul (power d 3) thirdUnits[j]!) == reduce 5 (mul r s)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The computed branch constant and translated origin have the required
residues, and the two vectors of eight odd global characters are independent. -/
theorem global_unit_certificate :
    mul (sub 1 z) beta = mul (16*17^4 % 25) (add 1 z) ∧
    permute 16 x₀ = x₀ ∧ reduce 5 (add (power x₀ 5) (power beta 2)) = 0 ∧
    (List.range 8).all checkUnit = true ∧
    inverseCheck 8 firstRows firstInverse (fun i j => limb firstUnits[i]! j) = true ∧
    inverseCheck 8 thirdRows thirdInverse (fun i j => limb thirdUnits[i]! j) = true := by
  decide +kernel

/-- Sixteen nonsingular sample points pass the square-root and local
Kummer-character checks at precision 25. -/
theorem point_certificate :
    (List.range 16).all (fun i => testPoint (parameter seeds[i]!) chars[i]!) = true := by
  decide +kernel

/-- The local logarithms span all sixteen coordinates of the real local
field squared. The specified combination represents the prime-field tangent
(0,1), and its Kummer character has constant coefficient 4 modulo 5. -/
theorem tangent_certificate :
    inverseCheck 16 localRows localInverse (fun i j => entry localColumns[i]! j) = true ∧
    (List.range 32).all (fun j =>
      ((List.range 16).foldl (fun s i => s + weights[i]! * entry localColumns[i]! j) 0) % 5 ==
        (if j=16 then 1 else 0)) = true ∧
    ((List.range 16).foldl (fun s i => s+weights[i]! * limb chars[i]! 0) 0) % 5 = 4 := by
  decide +kernel

end Proofs.Beal.SeventeenRamifiedTangent
