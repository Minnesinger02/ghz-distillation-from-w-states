"""Regression cases for the Lean audit parser. Uses the standard library."""
import unittest
from check import dependencies


class TestAudit(unittest.TestCase):
    name = ["test"]
    line = "'S7.test' depends on axioms: [propext, Quot.sound]"

    def test_unrelated_diagnostics(self):
        decorated = "warning: remote URL changed\n" + self.line + "\ninfo: done"
        self.assertEqual(dependencies(decorated, self.name),
                         dependencies(self.line, self.name))

    def test_reject_incomplete(self):
        for log in ("", self.line + "\n" + self.line, self.line + "\n'S7.bad' unknown"):
            with self.assertRaises(ValueError):
                dependencies(log, self.name)

    def test_dependencies(self):
        with self.assertRaises(ValueError):
            dependencies(self.line.replace("propext", "sorryAx"), self.name)
        self.assertNotEqual(dependencies(self.line, self.name),
                            dependencies(self.line.replace("propext, ", ""), self.name))

    def test_order(self):
        pair = self.line + "\n'S7.next' does not depend on any axioms"
        self.assertEqual(dependencies(pair, ["test", "next"])["next"], frozenset())
        with self.assertRaises(ValueError):
            dependencies(pair, ["next", "test"])


if __name__ == "__main__":
    unittest.main()
