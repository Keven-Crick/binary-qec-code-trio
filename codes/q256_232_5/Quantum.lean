-- Copyright 2026 Keven Crick. SPDX-License-Identifier: Apache-2.0
-- Modified excerpt: retain the instance predicates and three finite checks.
import Instance
namespace Cert
def mask : Nat := (1 <<< 256) - 1
def swapXZ (a : Nat) := (a >>> 256) ||| ((a &&& mask) <<< 256)
def foldX (a j : Nat) := a ^^^ (a >>> j)
def parity (a : Nat) : Nat :=
  (foldX (foldX (foldX (foldX (foldX (foldX (foldX (foldX
    (foldX a 256) 128) 64) 32) 16) 8) 4) 2) 1) &&& 1
def dot (a b : Nat) := parity (a &&& b)
def sym (a b : Nat) := dot a (swapXZ b)
def allZero (a : Nat) := checks.all (fun r => sym a r == 0)
def syndrome (a : Nat) := checks.foldr (fun r v => 2 * v + sym a r) 0
def occ (a : Nat) := (a ||| (a >>> 256)) &&& mask
def skipBit (a : Nat) := a &&& (a-1)
def five (a : Nat) : Bool :=
  let tail := skipBit (skipBit (skipBit (skipBit (occ a))))
  tail != 0 && skipBit tail == 0

theorem commutes : checks.length = 24 ∧ checks.all allZero = true := by decide +kernel

def rightInverse : Bool :=
  (List.range 24).all fun j =>
    (List.range 24).all fun i =>
      dot (checks[i]?.getD 0) (dualRows[j]?.getD 0) == (if i == j then 1 else 0)
theorem fullRankCertificate : rightInverse = true := by decide +kernel

def a := logical[0]?.getD 0
def b := logical[1]?.getD 0
theorem logicalPair :
    allZero a = true ∧ allZero b = true ∧ sym a b = 1 ∧
    five a = true ∧ five b = true := by decide +kernel

end Cert
