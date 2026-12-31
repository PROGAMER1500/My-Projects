import math
import turtle
import io
import os

def map_vertices(vertices):
    output_path = os.path.join(os.path.dirname(__file__), "Vertices.txt")
    with io.open(output_path, "w", encoding="utf-8") as file:
        for vertex in vertices:
            file.write(str(vertex) + "\n")
    return vertices


def Polygon_Vertices(sides, direction, radius, position):
    angle = math.radians(360 / sides)
    direction_rad = math.radians(direction)
    vertices = []
    for i in range(sides):
        x = position[0] + radius * math.cos(i * angle + direction_rad)
        y = position[1] + radius * math.sin(i * angle + direction_rad)
        vertices.append(turtle.Vec2D(x, y))
    return vertices


def draw_polygon(vertices):
    if not vertices:
        return

    turtle.penup()
    turtle.goto(vertices[0][0], vertices[0][1])
    turtle.pendown()

    for vertex in vertices[1:]:
        turtle.goto(vertex[0], vertex[1])

    turtle.goto(vertices[0][0], vertices[0][1])
    turtle.penup()


def main():
    sides = int(input("Enter the number of sides for the polygon: "))
    direction = float(input("Enter the direction (In degrees): "))
    radius = float(input("Enter the radius of the polygon: "))
    position = [
        float(input("Enter the x-coordinate of the center: ")),
        float(input("Enter the y-coordinate of the center: ")),
    ]

    vertices = Polygon_Vertices(sides, direction, radius, position)
    polygon = map_vertices(vertices)
    print(polygon)
    draw_polygon(polygon)
    input("Press enter to exit!")
    quit()


if __name__ == "__main__":
    main()